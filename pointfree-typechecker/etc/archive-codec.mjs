// Postfix certificates for the archived 66-scheme catalogue and their 49-scheme expansions.
import assert from "node:assert/strict";

const starts = [0, 11, 18, 36], domains = [32, 35, 37, 41];
export const [P, I, K, S] = [0, 1, 2, 3];

function digits(value) {
    const bytes = [0];
    for (let n = BigInt(value); n; n = (n-1n)/255n) bytes.push(Number((n-1n)%255n) + 1);
    return bytes.reverse();
}
export const leaf = (tag, ranks) => [tag, ...ranks.flatMap(digits)];
export const universe = rank => leaf(1, [rank]);
export const apply = (f, ...xs) => xs.reduce((fn, x) => [...fn, ...x, 0], f);
// Canonical PTS certificate Nats. Positions on the wire are numbered from one.
export function encodeNat(value) {
  let n = BigInt(value);
  if (n < 0n || n >= 1n << 63n) throw new RangeError("Nat overflow");
  let length = 1, bits = 7n;
  while (n >> bits) {
    bits += BigInt(8 * length - 1);
    length *= 2;
  }
  const bytes = Buffer.alloc(length);
  for (let pos = length; pos; --pos) {
    const boundary = (pos & (pos - 1)) === 0;
    bytes[pos - 1] = Number(n & (boundary ? 127n : 255n)) | (boundary && pos < length ? 128 : 0);
    n >>= boundary ? 7n : 8n;
  }
  return bytes;
}

export function readNat(bytes, start) {
  let n = 0n, end = 1, bits = 0n, previous = 0n;
  for (let pos = 1; pos <= 16; ++pos) {
    if (start + pos > bytes.length) throw new RangeError("Truncated Nat");
    const b = bytes[start + pos - 1], boundary = pos === end;
    const width = boundary ? 7n : 8n;
    n = (n << width) | BigInt(boundary ? b & 127 : b);
    if (n >= 1n << 63n) throw new RangeError("Nat overflow");
    bits += width;
    if (boundary) {
      if (!(b & 128)) {
        if (pos > 1 && n >> previous === 0n) throw new RangeError("Nonminimal Nat");
        return [n, start + pos];
      }
      previous = bits;
      end *= 2;
    }
  }
  throw new RangeError("Nat overflow");
}

export function nativeForms(hex) {
    if (hex === "!") return hex;
    const bytes = Buffer.from(hex, "hex"), parts = [];
    let pending = 2, pos = 0;
    while (pending--) {
        const tag = bytes[pos++];
        parts.push(Buffer.of(tag));
        if (tag === 0) {
            let n = 0n;
            while (bytes[pos]) n = n * 255n + BigInt(bytes[pos++]);
            assert.equal(bytes[pos++], 0);
            parts.push(encodeNat(n));
        } else if (tag === 1) {
            parts.push(encodeNat(bytes.readUInt32LE(pos))); pos += 4;
        } else { assert.ok(tag >= 2 && tag <= 4); pending += 2; }
    }
    assert.equal(pos, bytes.length);
    return Buffer.concat(parts).toString("hex");
}
const wireLeaf = (tag, ranks) => [tag, ...ranks.flatMap(r => [...encodeNat(r)])];
export const wireUniverse = rank => wireLeaf(1,[rank]);
export function shapeTag(r) {
    const prefix = r.tail === 3 ? r.domains.length : [4, 11].includes(r.tail) ? 7 : 0;
    return (r.family << 6) | (prefix << 3) | r.cut;
}
export function retained(r) {
    return r.cut > 0 && !(r.family === P && r.no === 4) &&
           !(r.family === K && [13, 14].includes(r.no));
}
const max = (a, b) => a > b ? a : b;
function rank(part, [a,b,c]) {
    if (part <= 3) return 0n;
    switch (part) {
    case 4: return a;
    case 5: case 8: return b;
    case 11: return c;
    case 12: return a + 1n;
    case 13: return max(a,b) + 1n;
    case 14: return max(max(a+1n,b+1n), c);
    case 15: return max(a+1n,b);
    default: throw Error("No universe rank for reference descriptor " + part);
    }
}

export function fullCatalogue(memory) {
    const data = new Uint8Array(memory.buffer);
    const rows = Array.from({ length: 66 }, (_, i) => {
        const family = starts.findLastIndex(first => first <= i);
        const [fields, n, cut, tail] = data.slice(64 + 4*i, 68 + 4*i);
        return { family, no: i - starts[family] + 1, oldTag: i + 2, fields, cut, tail,
                 domains: [...data.slice(domains[family], domains[family] + n)] };
    });
    const row = (family, no) => rows[starts[family] + no - 1];

    // Implement the application witnesses from CatalogueProductCompression and CatalogueCompact.
    function expand(r, ranks) {
        if (retained(r)) return wireLeaf(shapeTag(r), ranks);
        const [a,b,c] = ranks;
        const atom = (f, no, ...rs) => expand(row(f, no), rs);
        if (!r.cut) {
            const family = rows.find(s => s.family === r.family && s.cut === 1 &&
                s.domains.length === r.domains.length && s.tail === r.tail);
            assert.ok(family);
            const q = r.domains.slice(1).reduceRight((u,d) => max(rank(d,ranks)+1n, u), rank(r.tail,ranks));
            return apply(atom(P,1,0n,q), wireUniverse(a), expand(family, ranks));
        }
        if (r.family === P && r.no === 4)
            return apply(atom(K,1,0n,0n), wireUniverse(0), wireUniverse(a), wireUniverse(b));
        if (r.family === K && r.no === 13)
            return apply(atom(K,1,0n,0n), wireUniverse(1), wireUniverse(a), atom(P,5,b,c));
        assert.ok(r.family === K && r.no === 14);
        return apply(atom(K,1,1n,0n), atom(P,5,b,0n), wireUniverse(a), atom(P,4,b,c));
    }

    function translate(bytes) {
        const output = [];
        let i = 0;
        while (i < bytes.length) {
            const tag = bytes[i++];
            if (tag === 0) {
                output.push(0);
                continue;
            }
            const r = rows[tag - 2];
            assert.ok(tag === 1 || r, "Unknown archived scheme " + tag);
            const ranks = [];
            const fields = tag === 1 ? 1 : r.fields;
            for (let j = 0; j < fields; j++) {
                let value = 0n;
                while (i < bytes.length && bytes[i]) value = value * 255n + BigInt(bytes[i++]);
                assert.ok(i < bytes.length, "Unterminated archived rank");
                i++;
                ranks.push(value);
            }
            for (const byte of (tag === 1 ? wireUniverse(ranks[0]) : expand(r, ranks))) output.push(byte);
        }
        return Uint8Array.from(output);
    }
    return { rows, row, expand, translate };
}
