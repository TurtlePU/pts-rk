use anyhow::{Context, Result, bail, ensure};

const TITLE: &[u8] = b"Explicit PTSrk Proof Certificate v7";

const RAW: [u8; 6] = [8, 9, 13, 12, 11, 10];
const PROOF: [u8; 8] = [16, 17, 21, 20, 19, 18, 22, 23];
const PATH: u8 = 24;
const DONE: u8 = 32;
const STEP: u8 = 33;
const EMPTY: u8 = 56;
const ENTRY: u8 = 57;

type Id = usize;
struct Node {
    opcode: u8,
    payload: u64,
    size: usize,
    children: Vec<Id>,
}

struct Parser<'a> {
    bytes: &'a [u8],
    nodes: Vec<Node>,
}

impl Parser<'_> {
    fn byte(&mut self) -> Result<u8> {
        let (&b, rest) = self.bytes.split_first().context("truncated XPR7 field")?;
        self.bytes = rest;
        Ok(b)
    }

    fn nat(&mut self) -> Result<u64> {
        let mut value = 0u128;
        let mut minimum = 0;
        let mut bits = 0;
        for position in 1usize..=16 {
            let b = self.byte()?;
            let boundary = position.is_power_of_two();
            let width = if boundary { 7 } else { 8 };
            value = (value << width) | u128::from(if boundary { b & 127 } else { b });
            bits += width;
            if boundary {
                if b < 128 {
                    ensure!(value >= minimum, "noncanonical XPR7 integer");
                    ensure!(value <= i64::MAX as u128, "XPR7 integer overflow");
                    return Ok(value as u64);
                }
                minimum = 1u128 << bits;
            }
        }
        bail!("XPR7 integer overflow")
    }

    fn node(&mut self, opcode: u8, payload: u64, children: &[Id]) -> Id {
        let size = 1 + children.iter().map(|&i| self.nodes[i].size).sum::<usize>();
        let id = self.nodes.len();
        self.nodes.push(Node {
            opcode,
            payload,
            size,
            children: children.to_vec(),
        });
        id
    }

    fn raw(&mut self) -> Result<Id> {
        let mut parents = Vec::new();
        loop {
            let tag = self.byte()?;
            let &opcode = RAW.get(tag as usize).context("unknown XPR7 term tag")?;
            if matches!(tag, 2..=4) {
                parents.push((opcode, None));
                continue;
            }
            let payload = self.nat()?;
            let mut term = self.node(opcode, payload, &[]);
            loop {
                match parents.pop() {
                    None => return Ok(term),
                    Some((op, None)) => {
                        parents.push((op, Some(term)));
                        break;
                    }
                    Some((op, Some(left))) => term = self.node(op, 0, &[left, term]),
                }
            }
        }
    }

    fn path(&mut self) -> Result<Id> {
        let start = self.raw()?;
        let mut steps = Vec::new();
        while self.byte()? != 0 {
            steps.push((self.nat()?, self.raw()?));
        }
        let mut tail = self.node(DONE, 0, &[]);
        for (mark, result) in steps.into_iter().rev() {
            tail = self.node(STEP, mark, &[result, tail]);
        }
        Ok(self.node(PATH, 0, &[start, tail]))
    }

    fn proof(&mut self) -> Result<Id> {
        let mut stack = Vec::new();
        loop {
            let tag = self.byte()?;
            if tag == 8 {
                ensure!(stack.len() == 1, "expected exactly one completed proof");
                return Ok(stack[0]);
            }
            let &op = PROOF.get(tag as usize).context("unknown XPR7 proof tag")?;
            let mut pop = || stack.pop().context("missing XPR7 proof operand");
            let proof = match tag {
                0 | 1 | 5 => {
                    let payload = self.nat()?;
                    self.node(op, payload, &[])
                }
                7 => {
                    let index = self.nat()?;
                    self.node(op, index, &[pop()?])
                }
                _ => {
                    let right = pop()?;
                    let left = pop()?;
                    let fields = match tag {
                        2 => vec![self.raw()?, self.raw()?, left, right],
                        3 => vec![left, self.raw()?, right],
                        4 => vec![left, right],
                        6 => vec![left, right, self.path()?, self.path()?],
                        _ => unreachable!(),
                    };
                    self.node(op, 0, &fields)
                }
            };
            stack.push(proof);
        }
    }

    fn file(&mut self) -> Result<Id> {
        let count = self.nat()?;
        let mut library = self.node(EMPTY, 0, &[]);
        for entry in 0..count {
            let proof = self
                .proof()
                .with_context(|| format!("entry {entry} proof"))?;
            let ty = self
                .raw()
                .with_context(|| format!("entry {entry} classifier"))?;
            library = self.node(ENTRY, 0, &[library, proof, ty]);
        }
        ensure!(self.bytes.is_empty(), "trailing data after XPR7 entries");
        Ok(library)
    }

    fn encode(&self, root: Id) -> Result<Vec<bool>> {
        let words = self.nodes.len() * 4;
        let width = 2 * ((words + 1).ilog2() + 1);
        let mut bits = Vec::new();
        bits.try_reserve_exact(
            words
                .checked_mul(width as usize)
                .context("stream too large")?,
        )?;
        let mut pending = vec![root];
        let mut position = 0;
        while let Some(id) = pending.pop() {
            let node = &self.nodes[id];
            let end = position + node.size;
            let record = [u64::from(node.opcode), node.payload, end as u64, 0];
            for word in record {
                ensure!(
                    width >= 64 || word < 1u64 << width,
                    "record {position} value {word} exceeds the machine's {width}-bit word"
                );
                bits.extend((0..width).map(|bit| bit < 64 && word & (1u64 << bit) != 0));
            }
            position += 1;
            pending.extend(node.children.iter().rev());
        }
        Ok(bits)
    }
}

pub fn to_bits(certificate: &[u8]) -> Result<Vec<bool>> {
    let rest = certificate
        .strip_prefix(TITLE)
        .context("invalid XPR7 title")?;
    let bytes = rest
        .strip_prefix(b"\r\n")
        .or_else(|| rest.strip_prefix(b"\n"))
        .context("missing XPR7 title line ending")?;
    let mut parser = Parser {
        bytes,
        nodes: Vec::new(),
    };
    let root = parser
        .file()
        .with_context(|| format!("XPR7 near byte {}", certificate.len() - parser.bytes.len()))?;
    parser.encode(root)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_nat_widths() {
        let read = |bytes: &[u8]| {
            Parser {
                bytes,
                nodes: vec![],
            }
            .nat()
        };
        assert_eq!(read(&[127]).unwrap(), 127);
        assert_eq!(read(&[0xff, 0x7f]).unwrap(), 16383);
        assert_eq!(read(&[0x80, 0x80, 0x80, 0]).unwrap(), 16384);
        assert_eq!(
            read(&[0x80, 0x80, 0, 0x80, 0x40, 0, 0, 0]).unwrap(),
            1 << 29
        );
        let mut max = [
            0x80, 0x80, 0, 0x80, 0, 0, 0, 0x80, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x7f,
        ];
        assert_eq!(read(&max).unwrap(), i64::MAX as u64);
        max[7] = 0x81;
        assert!(read(&max).is_err());
        assert!(read(&[0x80; 16]).is_err());
        assert!(read(&[0x80, 0x80, 0x7f, 0x7f]).is_err());
    }
}
