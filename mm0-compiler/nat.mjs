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
