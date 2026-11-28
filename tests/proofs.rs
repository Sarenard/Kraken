use std::path::Path;
use std::process::Command;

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

include!(concat!(env!("OUT_DIR"), "/proof_tests.rs"));
