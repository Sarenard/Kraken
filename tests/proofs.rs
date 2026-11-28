use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

use serde_json::{Value, json};

fn fixture_command(fixture: &Path) -> Command {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture);
    assert!(path.is_file(), "Missing proof fixture {}", path.display());
    let mut command = Command::new(env!("CARGO_BIN_EXE_kraken"));
    command.arg(path);
    command
}

fn check_fixture(fixture: &Path, expected: i32) {
    let output = fixture_command(fixture).output().unwrap();
    assert_eq!(
        output.status.code(),
        Some(expected),
        "{} ({})\nstdout:\n{}\nstderr:\n{}",
        fixture.display(),
        output.status,
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    );
}

#[test]
fn open_goals_display_their_own_contexts() {
    let output = fixture_command(Path::new("tests/ShouldFail/open_induction.8pus"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    assert_eq!(String::from_utf8_lossy(&output.stdout), "ok     checked\n");
    assert_eq!(
        String::from_utf8_lossy(&output.stderr),
        concat!(
            "Error: pending has 2 unsolved goals\n\n",
            "Goal 1 of 2\n\n",
            "  n : N\n",
            "  k : N\n",
            "  ih : P k\n",
            "  ============================\n",
            "  P (Succ k)\n\n",
            "Goal 2 of 2\n\n",
            "  n : N\n",
            "  ============================\n",
            "  P Other\n",
        )
    );
}

#[test]
fn goals_display_named_recursive_definitions() {
    let output = fixture_command(Path::new("tests/ShouldFail/unfolded_goal.8pus"))
        .output()
        .unwrap();
    assert_eq!(output.status.code(), Some(2));
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.ends_with("  eq N (add n Zero) n\n"), "{stderr}");
}

#[test]
fn show_witnesses_prints_each_checked_proof_term() {
    let output = fixture_command(Path::new("tests/basic/easy.8pus"))
        .arg("--show-witnesses")
        .output()
        .unwrap();
    assert!(output.status.success());
    assert!(output.stderr.is_empty());
    assert_eq!(
        String::from_utf8_lossy(&output.stdout),
        "ok     easyimpl\n  fun (a : Type) => fun (x : a) => x\n"
    );
}

fn run_proof_prefix(source: &str) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_kraken"))
        .args(["--proof-state", "-"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(source.as_bytes())
        .unwrap();
    child.wait_with_output().unwrap()
}

fn proof_state(source: &str) -> Value {
    let output = run_proof_prefix(source);
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).unwrap()
}

#[test]
fn proof_state_replays_complete_commands_in_the_prefix() {
    let theorem = "Theorem id : forall A : Type, A -> A.";
    assert_eq!(proof_state(theorem), Value::Null);
    let intro = format!("{theorem}\r\nProof. intro a. intro\r\n");
    assert_eq!(
        proof_state(&intro),
        json!({"theorem": "id", "goals": [{"hypotheses": [["a", "Type"]], "conclusion": "a -> a"}]}),
    );
    let exact = format!("{intro}x. exact (* outer. (* inner.");
    assert_eq!(
        proof_state(&exact),
        json!({"theorem": "id", "goals": [{"hypotheses": [["a", "Type"], ["x", "a"]], "conclusion": "a"}]}),
    );
    let solved = format!("{exact} *) *) x.");
    assert_eq!(proof_state(&solved), json!({"theorem": "id", "goals": []}));
    assert_eq!(proof_state(&format!("{solved} Qed.")), Value::Null);
    assert_eq!(
        proof_state(&format!(
            "{solved} Qed. Theorem reuse : forall A : Type, A -> A. Proof. exact id."
        )),
        json!({"theorem": "reuse", "goals": []}),
    );
}

#[test]
fn proof_state_shows_induction_goals_with_separate_contexts() {
    let source = include_str!("ShouldFail/open_induction.8pus");
    let (open_proof, _) = source.rsplit_once("Qed.").unwrap();
    assert_eq!(
        proof_state(open_proof),
        json!({"theorem": "pending", "goals": [
            {"hypotheses": [["n", "N"], ["k", "N"], ["ih", "P k"]], "conclusion": "P (Succ k)"},
            {"hypotheses": [["n", "N"]], "conclusion": "P Other"},
        ]}),
    );
    let closed = run_proof_prefix(source);
    assert_eq!(closed.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&closed.stderr).contains("pending has 2 unsolved goals"));
}

#[test]
fn proof_state_reports_invalid_completed_commands() {
    let source = "Theorem id : forall A : Type, A -> A.\nProof.\nexact .";
    let output = run_proof_prefix(source);
    assert_eq!(output.status.code(), Some(2));
    assert!(String::from_utf8_lossy(&output.stderr).contains("Invalid proof syntax at line 3"));
}

include!(concat!(env!("OUT_DIR"), "/proof_tests.rs"));
