use pts_rk_runtime::{serial::SerialMachine, xpr7};
use serde::Deserialize;
use std::{sync::OnceLock, time::Instant};

fn compact() -> &'static SerialMachine {
    static MACHINE: OnceLock<SerialMachine> = OnceLock::new();
    MACHINE.get_or_init(|| {
        SerialMachine::from_gzip(&include_bytes!("../../inet/compact.narrow.json.gz")[..]).unwrap()
    })
}

fn tree() -> &'static SerialMachine {
    static MACHINE: OnceLock<SerialMachine> = OnceLock::new();
    MACHINE.get_or_init(|| {
        SerialMachine::from_gzip(&include_bytes!("../../inet/tree.narrow.json.gz")[..]).unwrap()
    })
}

fn report(machine: &SerialMachine, name: &str, bits: &[bool], expected: bool) -> (usize, usize) {
    let start = Instant::now();
    let (verdict, stats) = machine.check(bits).unwrap();
    eprintln!(
        "{name}: {} bits, {verdict}, {stats:?}, {:?}",
        bits.len(),
        start.elapsed()
    );
    assert_eq!(verdict, expected);
    (stats.total_interactions, stats.rounds)
}

fn fixture(name: &str) -> (usize, usize) {
    #[derive(Deserialize)]
    struct Case {
        name: String,
        bits: String,
        accept: bool,
    }
    let cases: Vec<Case> =
        serde_json::from_str(include_str!("../../inet/compact-examples.json")).unwrap();
    let case = cases.into_iter().find(|c| c.name == name).unwrap();
    let bits: Vec<_> = case.bits.bytes().map(|b| b == b'1').collect();
    report(compact(), name, &bits, case.accept)
}

#[test]
fn short_streams() {
    assert_eq!(fixture("empty_file"), (8_176, 7_104));
    assert_eq!(fixture("trailing_bit"), (119, 119));
    for n in 0..=8 {
        for i in 0..(1 << n) {
            let bits: Vec<_> = (0..n).map(|k| (i & (1 << k)) != 0).collect();
            for machine in [compact(), tree()] {
                assert!(!machine.check(&bits).unwrap().0);
            }
        }
    }
}

#[test]
fn universe() {
    for rank in [0, 1] {
        let xpr = [
            b"Explicit PTSrk Proof Certificate v7\n",
            &[1, 0, 0, 8, 0, rank][..],
        ]
        .concat();
        let bits = xpr7::to_bits(&xpr).unwrap();
        let counts = report(compact(), "compact universe", &bits, rank == 0);
        assert_eq!(counts, [(29_204, 26_437), (29_287, 26_520)][rank as usize]);
        let words = [48, 0, 4, 0, 40, 0, 2, 0, 16, 0, 3, 0, 8, rank, 4, 0];
        let tree_bits: Vec<_> = words
            .into_iter()
            .flat_map(|w| (0..10).map(move |k| u16::from(w) & (1 << k) != 0))
            .collect();
        let counts = report(tree(), "tree universe", &tree_bits, rank == 0);
        let expected = [16_801, 16_883][rank as usize];
        assert_eq!(counts, (expected, expected));
    }
}

#[test]
#[ignore = "large graph, use release mode"]
fn nested_use() {
    assert_eq!(fixture("nested_use"), (1_816_072, 505_212));
}

#[test]
#[ignore = "large graph, use release mode"]
fn changed_rank() {
    assert_eq!(fixture("changed_rank"), (1_816_375, 508_349));
}

#[test]
#[ignore = "large graph, use release mode"]
fn cast() {
    for mark in [0, 1] {
        #[rustfmt::skip]
        let body = [
            1, 0,0, 0,0, 1,0, 3,0,0, 0,0, 2,0,0,0,0, 6,
            0,0, 0, 2,3,0,0,1,0,0,0, 1,mark,0,0, 0,
            8, 2,3,0,0,1,0,0,0,
        ];
        let bytes = [b"Explicit PTSrk Proof Certificate v7\n", &body[..]].concat();
        let counts = report(
            compact(),
            "cast",
            &xpr7::to_bits(&bytes).unwrap(),
            mark == 0,
        );
        assert_eq!(
            counts,
            [(270_717, 222_088), (269_582, 220_953)][mark as usize]
        );
    }
}

#[test]
#[ignore = "loads the original catalogs for differential testing"]
fn compare_originals() {
    for (new, bytes) in [
        (
            compact(),
            &include_bytes!("../../inet/compact.polarized.json.gz")[..],
        ),
        (
            tree(),
            &include_bytes!("../../inet/tree.polarized.json.gz")[..],
        ),
    ] {
        let old = SerialMachine::from_gzip(bytes).unwrap();
        for n in 0..=8 {
            for i in 0..(1 << n) {
                let bits: Vec<_> = (0..n).map(|k| (i & (1 << k)) != 0).collect();
                let (v, a) = old.check(&bits).unwrap();
                let (w, b) = new.check(&bits).unwrap();
                assert_eq!(v, w);
                assert!(b.rounds < a.rounds && b.total_interactions < a.total_interactions);
            }
        }
    }
}
