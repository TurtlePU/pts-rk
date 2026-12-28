use pts_rk_runtime::xpr7::to_bits;
use serde::Deserialize;

fn file(body: &[u8]) -> Vec<u8> {
    [b"Explicit PTSrk Proof Certificate v7\n", body].concat()
}

fn rocq(name: &str) -> Vec<bool> {
    #[derive(Deserialize)]
    struct Fixture {
        name: String,
        bits: String,
    }
    let fixtures: Vec<Fixture> =
        serde_json::from_str(include_str!("../../inet/compact-examples.json")).unwrap();
    fixtures
        .into_iter()
        .find(|f| f.name == name)
        .unwrap()
        .bits
        .bytes()
        .map(|b| b == b'1')
        .collect()
}

#[test]
fn matches_rocq_serial_streams() {
    let empty = to_bits(&file(&[0])).unwrap();
    assert_eq!(empty, rocq("empty_file"));
    assert_eq!([empty, vec![false]].concat(), rocq("trailing_bit"));
    for (rank, name) in [(0, "nested_use"), (1, "changed_rank")] {
        #[rustfmt::skip]
        let nested = file(&[
            3,
            0,0, 1,0, 1,0, 3,1,1, 3,4,1,0,1,1, 8, 4,0,0,4,1,0,1,1,
            0,0, 0,0, 4, 1,0, 3,4,0,0,0,0, 8, 4,4,0,0,0,0,4,0,0,0,0,
            0,0, 7,0, 7,1, 8, 4,0,0,0,rank,
        ]);
        assert_eq!(to_bits(&nested).unwrap(), rocq(name));
    }
}

fn records(bits: &[bool], width: usize) -> Vec<[u64; 4]> {
    assert_eq!(bits.len() % (width * 4), 0);
    bits.chunks_exact(width * 4)
        .map(|row| {
            std::array::from_fn(|i| {
                row[i * width..(i + 1) * width]
                    .iter()
                    .rev()
                    .fold(0, |v, &b| 2 * v + u64::from(b))
            })
        })
        .collect()
}

#[test]
fn preserves_cast_paths_and_marks() {
    for mark in [0, 1] {
        #[rustfmt::skip]
        let cast = file(&[
            1, 0,0, 0,0, 1,0, 3,0,0, 0,0, 2,0,0,0,0, 6,
            0,0, 0,
            2,3,0,0,1,0,0,0, 1,mark,0,0, 0,
            8, 2,3,0,0,1,0,0,0,
        ]);
        let rows = records(&to_bits(&cast).unwrap(), 14);
        let expected = [
            (57, 29),
            (56, 2),
            (22, 24),
            (16, 4),
            (21, 12),
            (8, 6),
            (8, 7),
            (20, 11),
            (16, 9),
            (8, 10),
            (17, 11),
            (16, 12),
            (24, 15),
            (8, 14),
            (32, 15),
            (24, 24),
            (13, 21),
            (12, 20),
            (8, 19),
            (9, 20),
            (8, 21),
            (33, 24),
            (8, 23),
            (32, 24),
            (13, 29),
            (12, 28),
            (8, 27),
            (9, 28),
            (8, 29),
        ];
        assert_eq!(rows.len(), expected.len());
        for (row, (op, end)) in rows.iter().zip(expected) {
            let payload = if op == 33 { mark as u64 } else { 0 };
            assert_eq!(*row, [op, payload, end, 0]);
        }
    }
}

#[test]
fn globals_and_multibyte_payloads() {
    let bits = to_bits(&file(&[1, 5, 0x81, 0, 8, 5, 0x81, 1])).unwrap();
    assert_eq!(
        records(&bits, 10),
        [
            [57, 0, 4, 0],
            [56, 0, 2, 0],
            [18, 128, 3, 0],
            [10, 129, 4, 0]
        ]
    );
    let crlf = b"Explicit PTSrk Proof Certificate v7\r\n\x00";
    assert_eq!(to_bits(crlf).unwrap(), rocq("empty_file"));
}

#[test]
fn rejects_malformed_input_and_never_truncates_payloads() {
    assert!(to_bits(b"bad title\n\x00").is_err());
    for body in [
        &[][..],
        &[0, 1],
        &[0x80, 0],
        &[0x80],
        &[1, 8],
        &[1, 9],
        &[1, 7, 0],
        &[1, 2],
        &[1, 0, 0, 0, 0, 8, 0, 0],
        &[1, 0, 0, 8, 6],
        &[1, 0, 0, 8, 2, 0, 0],
        &[1, 0, 0, 0, 0, 6, 0, 0, 1],
        &[1, 0, 0, 8, 0, 0, 0],
    ] {
        assert!(to_bits(&file(body)).is_err(), "accepted {body:?}");
    }
    let err = to_bits(&file(&[1, 0, 0x88, 0, 8, 0, 0])).unwrap_err();
    assert!(err.to_string().contains("10-bit"));
}

#[test]
fn deep_prefix_terms_do_not_use_the_call_stack() {
    let mut bytes = file(&[1, 0, 0, 8]);
    bytes.extend(std::iter::repeat_n(2, 20_000));
    bytes.extend(std::iter::repeat_n(0, 40_002));
    assert_eq!(to_bits(&bytes).unwrap().len(), 40_004 * 4 * 36);
}
