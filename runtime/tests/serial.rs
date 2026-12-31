mod fixtures;

use fixtures::{cast_file, rocq_example, xpr_file};
use pts_rk_runtime::{serial::SerialMachine, xpr7};
use std::{sync::LazyLock, time::Instant};

static COMPACT_MACHINE: LazyLock<SerialMachine> =
    LazyLock::new(|| SerialMachine::from_compact_table().unwrap());
static TREE_MACHINE: LazyLock<SerialMachine> =
    LazyLock::new(|| SerialMachine::from_tree_table().unwrap());

fn report(
    machine: &SerialMachine,
    name: &str,
    bits: &[bool],
    expected_verdict: bool,
) -> (usize, usize) {
    let start = Instant::now();
    let (verdict, stats) = machine.check(bits).unwrap();
    eprintln!(
        "{name}: {} bits, {verdict}, {stats:?}, {:?}",
        bits.len(),
        start.elapsed()
    );
    assert_eq!(verdict, expected_verdict);
    (stats.total_interactions, stats.rounds)
}

fn fixture(name: &str) -> (usize, usize) {
    let (bits, expected_verdict) = rocq_example(name);
    report(&COMPACT_MACHINE, name, &bits, expected_verdict)
}

#[test]
fn short_streams() {
    assert_eq!(fixture("empty_file"), (8_953, 7_881));
    assert_eq!(fixture("trailing_bit"), (122, 122));
    for n in 0..=8 {
        for i in 0..(1 << n) {
            let bits: Vec<_> = (0..n).map(|k| (i & (1 << k)) != 0).collect();
            for machine in [&COMPACT_MACHINE, &TREE_MACHINE] {
                assert!(!machine.check(&bits).unwrap().0);
            }
        }
    }
}

#[test]
fn universe() {
    for rank in [0, 1] {
        let xpr = xpr_file(&[1, 0, 0, 8, 0, rank]);
        let bits = xpr7::to_bits(&xpr).unwrap();
        let counts = report(&COMPACT_MACHINE, "compact universe", &bits, rank == 0);
        assert_eq!(counts, [(32_004, 29_236), (32_187, 29_419)][rank as usize]);
        let words = [48, 0, 4, 0, 40, 0, 2, 0, 16, 0, 3, 0, 8, rank, 4, 0];
        let tree_bits: Vec<_> = words
            .into_iter()
            .flat_map(|w| (0..10).map(move |k| u16::from(w) & (1 << k) != 0))
            .collect();
        let counts = report(&TREE_MACHINE, "tree universe", &tree_bits, rank == 0);
        let expected_count = [18_816, 18_998][rank as usize];
        assert_eq!(counts, (expected_count, expected_count));
    }
}

#[test]
#[ignore = "large graph, use release mode"]
fn nested_use() {
    assert_eq!(fixture("nested_use"), (1_852_396, 540_780));
}

#[test]
#[ignore = "large graph, use release mode"]
fn changed_rank() {
    assert_eq!(fixture("changed_rank"), (1_853_075, 544_293));
}

#[test]
#[ignore = "large graph, use release mode"]
fn cast() {
    for mark in [0, 1] {
        let bytes = cast_file(mark);
        let counts = report(
            &COMPACT_MACHINE,
            "cast",
            &xpr7::to_bits(&bytes).unwrap(),
            mark == 0,
        );
        assert_eq!(
            counts,
            [(289_168, 240_550), (288_030, 239_412)][mark as usize]
        );
    }
}

fn sample_table() -> serde_json::Value {
    serde_json::json!({
        "format":"pts-rk-inet-v1",
        "symbols":[
            {"arity":0}, {"arity":1}, {"arity":0},
            {"arity":0}, {"arity":0}, {"arity":1}
        ],
        "rules":[],
        "input":{"digits":[1,5],"end":0,
            "controller":{"agents":[],"wires":[[[-1,0],[-1,1]]]}},
        "output":{
            "accept":{"agents":[2],"wires":[[[-1,0],[0,0]]]},
            "reject":{"agents":[3],"wires":[[[0,0],[-1,0]]]}
        }
    })
}

fn parse_table(table: &serde_json::Value) -> anyhow::Result<SerialMachine> {
    SerialMachine::from_json(&serde_json::to_vec(table)?)
}

#[test]
fn checks_the_serial_interface() {
    use serde_json::json;
    for (pointer, value) in [
        ("/format", json!("unknown")),
        ("/input/digits", json!([1, 1])),
        ("/input/digits", json!([0, 1])),
        ("/input/end", json!(1)),
        ("/output/accept/agents", json!([3])),
        ("/output/reject/agents", json!([5])),
        ("/output/reject/agents", json!([6])),
        ("/output/reject/wires", json!([[[0, 0], [0, 0]]])),
        ("/input/controller/wires/0/0", json!([-1, 2])),
    ] {
        let mut table = sample_table();
        *table.pointer_mut(pointer).unwrap() = value;
        assert!(parse_table(&table).is_err(), "{pointer}");
    }
}

#[test]
fn stuck_nets_are_execution_errors_even_with_a_verdict_at_the_root() {
    use serde_json::json;
    let mut table = sample_table();
    let run = |table: &serde_json::Value| {
        let machine = parse_table(table).unwrap();
        let err = machine.check(&[]).unwrap_err();
        assert!(err.to_string().contains("stuck net"));
    };
    run(&table);
    table["input"]["controller"] = json!({
        "agents":[2,4],"wires":[[[-1,0],[0,0]],[[1,0],[-1,1]]]
    });
    run(&table);
}
