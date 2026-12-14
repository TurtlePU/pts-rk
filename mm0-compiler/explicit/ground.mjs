// The public XPR7 prefix supplies the interpretation in MM0 declaration order.
import {encodeNat, readNat} from "../nat.mjs";
import {certificateLimit, VerificationLimit} from "../verification.mjs";
import {header, layout} from "./xpr.mjs";
import {binaryRows, replay} from "./nonbinding.mjs";

const tag = n => Buffer.of(n);
const unary = row => row.params.length === 0 && row.hyps.length <= 1;
const arrow = (domain, goal) => Buffer.concat([tag(4), domain, goal]);

function check(ok, message) {
  if (!ok) throw new Error(message);
}

// The descriptor has classifier Π _:T. T. Decode the first T and reuse its
// checked leaf fields to build the postfix formation proof for a lambda domain.
function proposition(classifier) {
  check(classifier[0] === 4, "Expected an identity classifier for a ground proposition");
  const formation = [], pending = [0]; // binder depth, or -1 to finish a product
  let at = 1;
  while (pending.length) {
    const depth = pending.pop();
    if (depth < 0) {
      formation.push(tag(4));
      continue;
    }
    const start = at, op = classifier[at++];
    if (op === 4) {
      pending.push(-1, depth + 1, depth);
      continue;
    }
    check(op === 0 || op === 1, "Ground interpretation types use universes, products and variables");
    const [value, end] = readNat(classifier, at);
    check(op === 0 || value < BigInt(depth), "Open ground interpretation type");
    formation.push(classifier.subarray(start, end));
    at = end;
  }
  const raw = classifier.subarray(1, at);
  check(raw.equals(classifier.subarray(at)), "Ground proposition entry must expose the same closed type twice");
  return {raw, formation: Buffer.concat(formation)};
}

export function groundModel(model, prefix) {
  check(model.sorts.length === 1 && model.sorts[0] === 6 &&
        model.ops.every(o => o.args.length === 0) && model.rows.every(unary),
        "Expected a ground theory with nullary atoms and at most one premise per rule");
  const entries = layout(prefix), atoms = [], axioms = [];
  const classifier = i => prefix.subarray(entries[i].classifier, entries[i].end);
  check(entries.length === model.ops.length + model.rows.filter(r => r.kind === 2).length,
        "Expected one model entry per proposition and one per public axiom");
  for (let i = 0; i < model.ops.length; ++i) atoms.push(proposition(classifier(i)));

  function statement(row) {
    const goal = atoms[row.goal.head].raw;
    return row.hyps.length ? arrow(atoms[row.hyps[0].head].raw, goal) : goal;
  }
  let index = atoms.length;
  for (const [i, row] of model.rows.entries()) {
    if (row.kind !== 2) continue;
    check(statement(row).equals(classifier(index)), "Ground axiom realizer has the wrong classifier");
    axioms[i] = index++;
  }

  const body = prefix.subarray(entries[0].start);
  function pin(bytes) {
    const all = layout(bytes);
    check(all.length > entries.length && bytes.subarray(all[0].start, all[entries.length-1].end).equals(body),
          "Ground certificate uses a different public interpretation");
    const last = all.at(-1);
    check(bytes.subarray(last.classifier, last.end).equals(statement(model.rows[model.wanted])),
          "Ground certificate proves a different public statement");
  }
  return {atoms, axioms, statement, body, count: entries.length, pin};
}

export function compileGround(model, bytes, interpretation) {
  const {rows, selected} = binaryRows(model, bytes);
  check(rows.every(unary), "Private lemmas must also be ground and unary");
  const live = [], roots = [], globals = [], order = [];
  live[selected] = true;
  for (let i = selected; i >= 0; --i) {
    if (!live[i] || rows[i].kind === 2) continue;
    const {root} = replay(model, rows, i, bytes);
    roots[i] = root;
    order.push(i);
    for (let p = root; p && p.hypothesis === undefined; p = p.premises[0]) live[p.callee] = true;
  }

  const ref = i => rows[i].kind === 2 ? interpretation.axioms[rows[i].public] : globals[i];
  const parts = [header, encodeNat(interpretation.count + order.length), interpretation.body];
  let length = parts.reduce((n, field) => n + field.length, 0), next = interpretation.count;
  function put(...fields) {
    for (const field of fields) {
      length += field.length;
      if (length > certificateLimit) throw new VerificationLimit("Explicit certificate exceeds the output byte budget");
      parts.push(field);
    }
  }

  for (const i of order.reverse()) {
    const row = rows[i], uses = [];
    if (row.hyps.length) put(interpretation.atoms[row.hyps[0].head].formation);
    let p = roots[i];
    while (p.premises?.length) {
      uses.push(ref(p.callee));
      p = p.premises[0];
    }
    if (p.hypothesis === undefined) put(tag(5), encodeNat(ref(p.callee)));
    else put(tag(1), encodeNat(0));
    for (const use of uses.reverse()) put(tag(7), encodeNat(use));
    if (row.hyps.length) put(tag(3), interpretation.atoms[row.goal.head].raw);
    put(tag(8), interpretation.statement(row));
    globals[i] = next++;
  }
  return Buffer.concat(parts, length);
}
