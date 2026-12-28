use std::{
    io::Write,
    process::{Command, Output, Stdio},
};

fn run(args: &[&str], input: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_pts-rk-runtime"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn command_line_formats_and_errors() {
    let out = run(&["convert"], b"Explicit PTSrk Proof Certificate v7\n\0");
    assert!(out.status.success());
    assert_eq!(out.stdout, b"000111000000100000000000\n");
    for (command, input) in [
        ("check", b"wrong title".as_slice()),
        ("check-bits", b"0x10"),
    ] {
        let out = run(&[command], input);
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
    }
}

#[test]
fn serial_rejection_has_a_distinct_exit_status() {
    let out = run(&["check-bits"], b"000111 000000 100000 000000 1\n");
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(out.stdout, b"reject\n");
    assert!(
        String::from_utf8(out.stderr)
            .unwrap()
            .contains("122 interactions, 122 rounds")
    );
}

#[test]
#[ignore = "nonempty compact reduction, run in release mode"]
fn check_universe_judgment() {
    let out = run(
        &["check"],
        b"Explicit PTSrk Proof Certificate v7\n\x01\0\0\x08\0\0",
    );
    assert!(out.status.success());
    assert_eq!(out.stdout, b"accept\n");
}

#[test]
#[ignore = "nonempty compact reduction, run in release mode"]
fn reject_changed_universe_classifier() {
    let out = run(
        &["check"],
        b"Explicit PTSrk Proof Certificate v7\n\x01\0\0\x08\0\x01",
    );
    assert_eq!(out.status.code(), Some(1));
    assert_eq!(out.stdout, b"reject\n");
}

#[test]
fn help_and_usage_errors() {
    let help = run(&["--help"], b"");
    assert!(help.status.success());
    let commands = String::from_utf8(help.stdout).unwrap();
    for name in ["check", "convert", "check-bits", "check-tree-bits"] {
        assert!(commands.contains(name));
        let help = run(&[name, "--help"], b"");
        assert!(help.status.success());
        assert!(String::from_utf8(help.stdout).unwrap().contains("[FILE]"));
    }
    for args in [
        &[][..],
        &["unknown"],
        &["check", "a", "b"],
        &["convert", "--unknown"],
    ] {
        let out = run(args, b"");
        assert_eq!(out.status.code(), Some(2));
        assert!(out.stdout.is_empty());
        assert!(!out.stderr.is_empty());
    }
}

#[test]
fn file_and_explicit_stdin_are_equivalent() {
    let data = b"Explicit PTSrk Proof Certificate v7\n\0";
    let path = std::path::Path::new(env!("CARGO_TARGET_TMPDIR")).join("empty file.xpr");
    std::fs::write(&path, data).unwrap();
    let file = run(&["convert", path.to_str().unwrap()], b"");
    let stdin = run(&["convert", "-"], data);
    assert!(file.status.success() && stdin.status.success());
    assert_eq!(file.stdout, b"000111000000100000000000\n");
    assert_eq!(file.stdout, stdin.stdout);
}
