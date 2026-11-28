use std::path::Path;
use std::process::Command;

fn check_fixture(fixture: &Path, expected: i32) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join(fixture);
    assert!(path.is_file(), "Missing proof fixture {}", path.display());
    let output = Command::new(env!("CARGO_BIN_EXE_kraken"))
        .arg(path)
        .output()
        .unwrap();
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

include!(concat!(env!("OUT_DIR"), "/proof_tests.rs"));
