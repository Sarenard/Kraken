const { execFile } = require("node:child_process");
const { existsSync } = require("node:fs");
const path = require("node:path");
const vscode = require("vscode");

function commandEnds(source) {
    // Periods delimit commands in Kraken, except inside nested (* ... *) comments.
    const ends = [];
    let depth = 0;
    for (let index = 0; index < source.length; index++) {
        if (source.startsWith("(*", index)) {
            depth++;
            index++;
        } else if (depth && source.startsWith("*)", index)) {
            depth--;
            index++;
        } else if (depth === 0 && source[index] === ".") {
            ends.push(index + 1);
        }
    }
    return ends;
}

function commandEndAtOrBefore(ends, offset) {
    return ends.findLast(end => end <= offset) ?? 0;
}

function moveOffset(offset, changes) {
    // Changes are expressed in the original document. Apply them from right to left.
    for (const change of [...changes].sort((a, b) => b.rangeOffset - a.rangeOffset)) {
        const { rangeOffset, rangeLength, text } = change;
        if (rangeOffset < offset) {
            offset = Math.max(rangeOffset, offset - rangeLength) + text.length;
        }
    }
    return offset;
}

function activate(context) {
    const sessions = new Map();
    let selectedDocument;
    let panel;

    const checkedRegion = vscode.window.createTextEditorDecorationType({
        backgroundColor: "rgba(46, 160, 67, 0.26)",
        overviewRulerColor: "rgba(46, 160, 67, 0.8)",
        overviewRulerLane: vscode.OverviewRulerLane.Right,
        rangeBehavior: vscode.DecorationRangeBehavior.ClosedClosed,
    });

    function updatePanel() {
        if (panel) {
            panel.webview.html = renderPanel(selectedDocument, sessions.get(selectedDocument));
        }
    }

    function updateDecorations() {
        for (const editor of vscode.window.visibleTextEditors) {
            const verified = sessions.get(editor.document)?.verified;
            const ranges = verified
                ? [new vscode.Range(new vscode.Position(0, 0), editor.document.positionAt(verified.length))]
                : [];
            editor.setDecorations(checkedRegion, ranges);
        }
    }

    function cancel(session) {
        clearTimeout(session?.timer);
        session?.controller.abort();
    }

    function replay(document, source, ends, delay = 0) {
        const previous = sessions.get(document);
        if (delay && previous?.source === source) {
            return;
        }
        cancel(previous);

        const oldVerified = previous?.verified ?? "";
        let common = 0;
        while (common < oldVerified.length && oldVerified[common] === source[common]) {
            common++;
        }
        const verified = source.slice(0, commandEndAtOrBefore(ends, common));
        const session = {
            source,
            verified,
            proof: verified === previous?.verified ? previous.proof : null,
            controller: new AbortController(),
            loading: source.length > 0,
        };
        sessions.set(document, session);
        updateDecorations();
        updatePanel();
        if (!source) {
            return;
        }

        const evaluate = async () => {
            const { signal } = session.controller;
            try {
                session.proof = await readProofState(document, source, signal);
                session.verified = source;
            } catch (error) {
                session.error = error.message;
            }
            session.loading = false;
            if (!signal.aborted) {
                updateDecorations();
                if (selectedDocument === document) {
                    updatePanel();
                }
            }
        };
        if (delay) {
            session.timer = setTimeout(evaluate, delay);
        } else {
            return evaluate();
        }
    }

    function selectCommand(chooseEnd) {
        const editor = vscode.window.activeTextEditor;
        if (editor?.document.languageId !== "kraken") {
            return;
        }

        selectedDocument = editor.document;
        const session = sessions.get(selectedDocument);
        const previous = session?.error ? session.verified.length : session?.source.length ?? 0;
        const text = editor.document.getText();
        const ends = commandEnds(text);
        const end = chooseEnd(editor, ends, previous);

        if (panel) {
            if (!panel.visible) {
                panel.reveal(vscode.ViewColumn.Beside, true);
            }
        } else {
            panel = vscode.window.createWebviewPanel(
                "kraken.proof", "Kraken Proof", { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
            );
            panel.onDidDispose(() => { panel = undefined; });
        }
        if (end > 0) {
            const last = editor.document.positionAt(end - 1);
            editor.revealRange(new vscode.Range(last, last), vscode.TextEditorRevealType.InCenterIfOutsideViewport);
        }
        return replay(editor.document, text.slice(0, end), ends);
    }

    context.subscriptions.push(
        checkedRegion,
        vscode.commands.registerCommand("kraken.nextCommand", () => selectCommand(
            (_, ends, previous) => ends.find(end => end > previous) ?? previous,
        )),
        vscode.commands.registerCommand("kraken.previousCommand", () => selectCommand(
            (_, ends, previous) => commandEndAtOrBefore(ends, previous - 1),
        )),
        vscode.commands.registerCommand("kraken.runToCursor", () => selectCommand(
            (editor, ends) => commandEndAtOrBefore(ends, editor.document.offsetAt(editor.selection.active)),
        )),
        vscode.commands.registerCommand("kraken.reset", () => selectCommand(() => 0)),
        vscode.window.onDidChangeActiveTextEditor(editor => {
            if (editor) {
                selectedDocument = editor.document.languageId === "kraken" ? editor.document : undefined;
                updatePanel();
            }
        }),
        vscode.window.onDidChangeVisibleTextEditors(updateDecorations),
        vscode.workspace.onDidChangeTextDocument(({ document, contentChanges }) => {
            const session = sessions.get(document);
            if (session?.source && contentChanges.length > 0) {
                const text = document.getText();
                const ends = commandEnds(text);
                const end = commandEndAtOrBefore(ends, moveOffset(session.source.length, contentChanges));
                replay(document, text.slice(0, end), ends, 120);
            }
        }),
        vscode.workspace.onDidCloseTextDocument(document => {
            cancel(sessions.get(document));
            sessions.delete(document);
            if (selectedDocument === document) {
                selectedDocument = undefined;
                updatePanel();
            }
        }),
        {
            dispose() {
                for (const session of sessions.values()) {
                    cancel(session);
                }
                panel?.dispose();
            },
        },
    );
}

function executableFor(document) {
    const root = vscode.workspace.getWorkspaceFolder(document.uri)?.uri.fsPath;
    const configured = vscode.workspace.getConfiguration("kraken", document.uri).get("executablePath");
    if (configured) {
        return path.resolve(root ?? path.dirname(document.fileName), configured);
    }
    const executable = process.platform === "win32" ? "kraken.exe" : "kraken";
    if (root) {
        for (const profile of ["debug", "release"]) {
            const candidate = path.join(root, "target", profile, executable);
            if (existsSync(candidate)) {
                return candidate;
            }
        }
    }
    return executable;
}

function readProofState(document, source, signal) {
    const executable = executableFor(document);
    return new Promise((resolve, reject) => {
        const child = execFile(executable, ["--proof-state", "-"], { signal, windowsHide: true }, (error, stdout, stderr) => {
            if (error?.code === "ENOENT") {
                reject(new Error("Kraken executable not found. Run cargo build in the Kraken workspace or set kraken.executablePath."));
            } else if (error) {
                reject(new Error(stderr.trim() || error.message));
            } else {
                try {
                    const proof = JSON.parse(stdout);
                    if (proof !== null && (typeof proof?.theorem !== "string" || !Array.isArray(proof?.goals))) {
                        throw new Error("Invalid proof state");
                    }
                    resolve(proof);
                } catch {
                    reject(new Error("Kraken returned an invalid proof state. Build the executable from this version of the repository."));
                }
            }
        });
        // The process can exit before reading the buffer. Its exit error is reported above.
        child.stdin.on("error", () => {});
        child.stdin.end(source);
    });
}

function escapeHtml(value) {
    return String(value).replace(/[&<>"']/g, char => ({
        "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;",
    })[char]);
}

function renderGoal(goal, number, total) {
    const hypotheses = goal.hypotheses.map(([name, type]) => `${name} : ${type}`).join("\n");
    return `<section>
        ${total > 1 ? `<h2>Goal ${number} of ${total}</h2>` : ""}
        <h3>Hypotheses</h3>
        ${hypotheses ? `<pre>${escapeHtml(hypotheses)}</pre>` : '<p class="muted">No local hypotheses.</p>'}
        <h3>${total === 1 ? "Goal" : "To prove"}</h3>
        <pre class="conclusion">${escapeHtml(goal.conclusion)}</pre>
    </section>`;
}

function renderPanel(document, session) {
    let body;
    if (!document) {
        body = '<p class="muted">Open a Kraken proof file to step through it.</p>';
    } else if (!session?.source) {
        body = '<p class="muted">Press Ctrl+↓ to run the first command.</p>';
    } else if (session.loading) {
        body = '<p class="muted">Checking…</p>';
    } else if (!session.proof) {
        body = session.error ? "" : '<p class="muted">Outside a proof.</p>';
    } else {
        const { theorem, goals } = session.proof;
        const details = goals.length === 0
            ? "<p>No goals remaining.</p>"
            : goals.map((goal, i) => renderGoal(goal, i + 1, goals.length)).join("");
        body = `<h1>${escapeHtml(theorem)}</h1>${details}`;
    }

    const location = document ? escapeHtml(path.basename(document.fileName)) : "";
    const end = session?.source ? document.positionAt(session.source.length - 1) : null;
    const position = end ? ` · Line ${end.line + 1}, column ${end.character + 1}` : "";
    const error = session?.error ? `<pre class="error" role="alert">${escapeHtml(session.error)}</pre>` : "";
    return `<!DOCTYPE html>
<html lang="en">
<head>
    <meta charset="UTF-8">
    <meta name="viewport" content="width=device-width, initial-scale=1">
    <meta http-equiv="Content-Security-Policy" content="default-src 'none'; style-src 'unsafe-inline'">
    <style>
        body { padding: 0 20px; }
        header { border-bottom: 1px solid var(--vscode-panel-border); padding: 14px 0; }
        h1 { font-size: 1.35em; overflow-wrap: anywhere; }
        h2 { font-size: 1.1em; }
        h3 { font-size: 1em; color: var(--vscode-descriptionForeground); }
        section + section { margin-top: 22px; border-top: 1px solid var(--vscode-panel-border); }
        pre { font-family: var(--vscode-editor-font-family); white-space: pre-wrap; overflow-wrap: anywhere; }
        .conclusion { padding: 10px 12px; background: var(--vscode-textCodeBlock-background); }
        .muted { color: var(--vscode-descriptionForeground); }
        .error { color: var(--vscode-errorForeground); }
    </style>
</head>
<body>
    ${location ? `<header class="muted">${location}${position}</header>` : ""}
    <main>${error}${body}</main>
</body>
</html>`;
}

module.exports = { activate };
