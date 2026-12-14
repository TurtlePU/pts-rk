// Each public spelling is checked against the same physical proof. The recipient
// sees only that spelling and the certificate compiled from the canonical text.
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import {existsSync, mkdtempSync, readFileSync, writeFileSync} from "node:fs";
import {join, resolve} from "node:path";
import {fileURLToPath} from "node:url";

const compiler = fileURLToPath(new URL("../", import.meta.url));
assert.ok(process.argv[2], "Usage: node tests/public-grammar.mjs BUILD");
const build = resolve(process.argv[2]), work = mkdtempSync(join(build, "public-grammar-"));
const jar = process.env.EXPLICIT_CHECKER_JAR ?? join(compiler, "../explicit/_build/kernels/kernels.jar");
const backends = process.env.EXPLICIT_CHECKER_JAR || existsSync(jar) ? ["wasm", "jvm"] : ["wasm"];
const counted = {accepted: 0, rejected: 0};

function run(program, args, expected = 0, options = {}) {
  const result = spawnSync(program, args, {timeout: 60000, ...options});
  if (result.error) throw result.error;
  assert.equal(result.status, expected, [program, ...args, result.stderr, result.stdout].join(" "));
  return result.stdout;
}
function write(name, data) {
  const path = join(work, name);
  writeFileSync(path, data);
  return path;
}
function edit(text, from, to) {
  assert.ok(text.includes(from), `Missing fixture text ${from}`);
  return text.replace(from, () => to);
}
function assemble(name, mm1) {
  const path = join(work, name + ".mmb");
  run(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", write(name + ".mm1", mm1), path]);
  return path;
}
function cases(name, theorem, mmb, canonical) {
  const cli = join(compiler, "compile.mjs"), recipient = join(compiler, "check-certificate.mjs");
  const original = write(name + ".mm0", canonical), certificate = join(work, name + ".xpr");
  run(process.execPath, [cli, build, original, mmb, theorem, certificate, "wasm", "conversion", "explicit"]);
  const bytes = readFileSync(certificate), previous = Buffer.from("previous output");
  return (label, text, valid = true, pin) => {
    const spec = write(name + "-" + label + ".mm0", text), model = pin ? [pin] : [];
    run(process.env.MM0C || "mm0-c", [mmb], valid ? 0 : 255, {input: readFileSync(spec)});
    for (const backend of backends) {
      const output = write(name + "-" + backend + ".xpr", previous);
      run(process.execPath, [cli, build, spec, mmb, theorem, output, backend, "conversion", "explicit", ...model], valid ? 0 : 1);
      assert.deepEqual(readFileSync(output), valid ? bytes : previous, label + " " + backend);
      run(process.execPath, [recipient, build, certificate, "--public", spec, theorem, "conversion", ...model],
        valid ? 0 : 1, {env: {...process.env, MM0_EXPLICIT_BACKEND: backend}});
    }
    ++counted[valid ? "accepted" : "rejected"];
  };
}

const projections = readFileSync(join(compiler, "fixtures/projections.mm0"), "utf8");
const projection = cases("projections", "first", join(compiler, "fixtures/projections.mmb"), projections);
const first = "first (P Q: wff):";
for (const [label, header] of [
  ["empty-regular", "first (: wff) (P Q: wff):"],
  ["empty-bound", "first {: wff} (P Q: wff):"],
  ["empty-formula", "first (P Q: wff) (: $ P $):"],
]) projection(label, edit(projections, first, header));
projection("named-hypotheses", edit(projections, first + " $ P $ > $ Q $ >",
  "first (P: wff) (Q: wff) (h: $ P $) (_: $ Q $):"));
for (const [label, delimiters, p] of [
  ["empty-both", "delimiter $ $;", "P"],
  ["empty-two-lists", "delimiter $$ $\n$;", "P"],
  ["left-only", "delimiter $ ( $ $$;", "(P )"],
  ["right-only", "delimiter $$ $ ) $;", "( P)"],
  ["both-sides", "delimiter $ ( ) $;", "(P)"],
  ["separate-sides", "delimiter $ ( $ $ ) $;", "(P)"],
]) projection(label, delimiters + "\n" + edit(projections, "$ P $ >", `$ ${p} $ >`));
projection("comments-and-keywords", edit(projections, first + " $ P $ > $ Q $ > $ P $;",
  "first (sort theorem: wff) -- punctuation in a comment: $ ;\n: $ sort $ > $ theorem $ > $ sort $;"));
for (const [label, bad] of [
  ["unknown-sort", "first (: missing) (P Q: wff):"], ["unknown-formula", "first (P Q: wff) (: $ missing $):"],
  ["bound-formula", "first (P Q: wff) {: $ P $}:"], ["missing-colon", "first () (P Q: wff):"],
  ["duplicate-variable", "first (P P: wff):"], ["after-hypothesis", "first (P: wff) (h: $ P $) (Q: wff):"],
]) projection(label, edit(projections, first, bad), false);
projection("anonymous-theorem", edit(projections, "theorem second", "theorem _"), false);
projection("different-premise-order", edit(projections, "$ P $ > $ Q $", "$ Q $ > $ P $"), false);
projection("multi-character-delimiter", edit(projections, "theorem first", "delimiter $ <> $;\ntheorem first"), false);
projection("tab-outside-math", edit(projections, "theorem first", "theorem\tfirst"), false);
projection("tab-inside-math", edit(projections, "$ P $", "$ P\t$"), false);

const fixtures = join(compiler, "tests/fixtures");
const binding = readFileSync(join(fixtures, "binding.mm0"), "utf8");
const bindingMmb = assemble("binding", readFileSync(join(fixtures, "binding.mm1")));
const bind = cases("binding", "folded", bindingMmb, binding);
bind("empty-dependent-group", edit(binding, "(P: wff x)", "(: wff x) (P: wff x)"));
bind("private-name", edit(binding.replaceAll(".d: obj", ".fresh: obj"),
  "$ all d ( conj P ( conj Q ( atom d ) ) ) $", "$ all fresh ( conj P ( conj Q ( atom fresh ) ) ) $"));
bind("anonymous-argument", edit(binding, "atom (t: obj): wff", "atom (: obj): obj > wff"));
const opaque = edit(binding, " = $ all d ( conj P ( conj Q ( atom d ) ) ) $", "");
const pin = write("definition.pin", run(process.execPath, [join(compiler, "explicit/definition-interpretation.mjs"),
  write("opaque.mm0", opaque), bindingMmb, "folded"]));
bind("opaque-with-pin", opaque, true, pin);
bind("changed-dependency", edit(binding, "(P: wff _x)", "(P: wff)"), false);
bind("changed-body", edit(binding, "conj P ( conj Q ( atom d ) )", "conj Q ( conj P ( atom d ) )"), false);
bind("bound-dependency-in-empty-group", edit(binding, "folded {x d: obj}", "folded {x d: obj} {: wff x}"), false);
bind("formula-in-definition", edit(binding, "(Q: wff): wff _x =", "(Q: wff) (: $ Q $): wff _x ="), false);

const signature = `pure free sort ghost;
strict sort obj;
strict sort mid;
strict provable sort wff;
term up: obj > mid;
term pred: mid > wff;
term yes: wff;
axiom keep (v: wff): $ v $ > $ v $ > $ v $;
term pair: wff > wff > wff;
`;
const pred = "pred ( up x )", body = "pair ( pair p yes ) ( pair yes ( pred ( up x ) ) )";
function theorem(premise, result) {
  return `theorem read (x: obj) (p: wff) (_hx: $ ${premise} $) (h: $ ${result} $): $ ${result} $`;
}
const raw = theorem(pred, body);
const syntax = cases("notation", "read", assemble("notation", signature + "pub " + raw + " = 'h;"), signature + raw + ";");
function spelling(declarations, result = body, premise = pred) {
  return signature + declarations + "\n" + theorem(premise, result) + ";";
}
const left = "delimiter $ ( ) + $; infixl pair: $ + $ prec 30; prefix yes: $ Y $ prec max;";
const leftClaim = spelling(left, "p+Y+(Y+(pred (up x)))"), rightClaim = edit(leftClaim, "infixl", "infixr");
syntax("infix-left", leftClaim);
syntax("infix-right", spelling("infixr pair: $ → $ prec 30; prefix yes: $_$ prec max;", "( p → _ ) → _ → ( pred ( up x ) )"));
const reversed = "notation pair (: wff) (a b: wff): wff = ($⟨$:10) b ($,$:9) a ($⟩$:9);";
const brackets = "⟨ ⟨ ( pred ( up x ) ) , yes ⟩ , ⟨ yes , p ⟩ ⟩";
syntax("permuted-arguments", spelling(reversed, brackets));
syntax("adjacent-arguments", spelling("notation pair (a b: wff): wff = ($PAIR$:max) a b;", "PAIR PAIR p yes PAIR yes ( pred ( up x ) )"));
syntax("repeated-prefix", spelling("prefix yes: $Y$ prec max; prefix yes: $Y$ prec max;", body.replaceAll("yes", "Y")));
syntax("largest-decimal-precedence", spelling("prefix yes: $Y$ prec 65529;", body.replaceAll("yes", "( Y )")));
syntax("transitive-coercion", spelling("coercion pred: mid > wff; coercion up: obj > mid;", "pair ( pair p yes ) ( pair yes x )", "x"));
syntax("sort-modifiers", edit(spelling(""), "pure free sort ghost", "free pure sort ghost"));
syntax("empty-axiom-binder", edit(spelling(""), "keep (v: wff)", "keep (v: wff) (: $ v $)"));
syntax("grouped-premises", edit(spelling(""), "keep (v: wff): $ v $ > $ v $ >", "keep (v: wff) (h1 h2: $ v $):"));
syntax("unknown-axiom-sort", edit(spelling(""), "keep (v: wff)", "keep (: missing) (v: wff)"), false);
syntax("formula-in-term", edit(spelling(""), "term pair:", "term pair (: $ yes $):"), false);
syntax("formula-in-notation", spelling(edit(reversed, "(: wff)", "(: $ yes $)")), false);
syntax("changed-fixity", rightClaim, false);
syntax("changed-argument-order", spelling(edit(reversed, ") b ($,$:9) a", ") a ($,$:9) b"), brackets), false);
for (const [label, declarations] of [
  ["reserved-parenthesis", "prefix yes: $($ prec max;"],
  ["conflicting-associativity", "infixl pair: $+$ prec 30; infixr pair: $→$ prec 30;"],
  ["conflicting-precedence", "prefix yes: $Y$ prec 10; prefix yes: $Y$ prec 11;"],
  ["infix-at-infinity", "infixr pair: $+$ prec max;"],
  ["first-refused-decimal-precedence", "prefix yes: $Y$ prec 65530;"],
  ["separator-at-infinity", edit(reversed, "$,$:9", "$,$:max")],
  ["duplicate-coercion", "coercion up: obj > mid; coercion up: obj > mid;"],
]) syntax(label, spelling(declarations), false);

// The same printed formula with the other associativity has its own valid proof.
const other = theorem(pred, "pair p ( pair yes ( pair yes ( pred ( up x ) ) ) )");
const right = cases("right-proof", "read", assemble("right-proof", signature + "pub " + other + " = 'h;"), signature + other + ";");
right("own-claim", rightClaim);
right("opposite-fixity", leftClaim, false);

console.log(`Public grammar: ${counted.accepted} equivalent spellings and ${counted.rejected} rejection cases passed with mm0-c and ${backends.join(" and ")}.`);
console.log("Public grammar artifacts:", work);
