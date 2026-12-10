import assert from "node:assert/strict";

// Independent target syntax. A string is a named reference resolved against
// the enclosing binders. Buffers are already-closed terms from the checker wire.
export const u0 = Buffer.from([0, 0]), u1 = Buffer.from([0, 1, 0]);
export const app = (fn, ...args) => args.reduce((f, x) => ({ tag: 2, f, x }), fn);
const bind = (tag, fields, body) => fields.reduceRight(
  (tail, [name, domain]) => ({ tag, name, domain, body: tail }), body);
export const pi = (fields, body) => bind(4, fields, body);
export const lam = (fields, body) => bind(3, fields, body);
export const arrow = (domain, codomain) => pi([["_", domain]], codomain);
export function encode(term, ctx = []) {
  if (Buffer.isBuffer(term)) return term;
  if (typeof term === "string") {
    const depth = ctx.lastIndexOf(term);
    assert.ok(depth >= 0, "unbound reference: " + term);
    const bytes = Buffer.alloc(5);
    bytes[0] = 1;
    bytes.writeUInt32LE(ctx.length - 1 - depth, 1);
    return bytes;
  }
  const tag = Buffer.from([term.tag]);
  if (term.tag === 2) return Buffer.concat([tag, encode(term.f, ctx), encode(term.x, ctx)]);
  return Buffer.concat([tag, encode(term.domain, ctx), encode(term.body, [...ctx, term.name])]);
}
