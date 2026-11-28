# Kraken

Kraken est un vérificateur de preuves écrit en Rust, une amélioration de Pieuvre (https://github.com/Sarenard/Pieuvre/)

Run Kraken on a proof file

```bash
cargo run -- <filename>
```

Run the tests

```bash
cargo test
```

## Installer ou réinstaller l’extension

```bash
cargo build && code --install-extension "$(python3 editors/vscode/package_vsix.py)" --force
```