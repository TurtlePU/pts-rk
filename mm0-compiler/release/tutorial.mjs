import assert from "node:assert/strict";
import {createHash} from "node:crypto";
import {app, arrow, encode, pi, u0} from "../tests/target.mjs";

export const sha256 = bytes => createHash("sha256").update(bytes).digest("hex");

export const tutorial = {
  revision: "0d414c0bfdaaeb7fea571895127abc1fa5a3d956",
  theorem: "id",
  publicOrdinal: 4,
  nativeProfile: "binding-calls",
  xpr: "6182acfaff44a3ffb3141a8b9762a5ebf3c904009e6b024efc2827b2aabc8e7b",
  interpretation: "8e29c6b4b68bb3972b16fde8d17557879d144a0b59b83c5116517ec7120ff950",
  specFile: "examples/tutorial/02-mm0-intro.mm0",
  proofFile: "examples/tutorial/03-mm1-intro.mm1",
  spec: "31229493d45fc69773d8be951bee538c4a1b50b792e8c370ce8f8d35e997040d",
  fullProof: "777fc66789be40ab67fd32248d45d01cf8b2999ba02b9adb1d537f62d16071d6",
  proofPrefix: "091a2fd238843b7caf8eb11500300aec5e37f3dd963a504ff8f1a9e86dfc943b",
  binary: "2c6e2a417a72ef9352a6a0fc37316468fe5fb7b3fa2b94794da5a2fdb49564dd",
  certificate: "28a901d39108178d79797a08a8f0ddacbac1f9b823af8c19c4c89c94c912afcc",
};

const holds = p => app("Pr", p);
const imp = (a, b) => app("imp", a, b);
const not = a => app("not", a);
const params = (...names) => names.map(name => [name, "W"]);
const ax1 = pi(params("a", "b"), holds(imp("a", imp("b", "a"))));
const ax2 = pi(params("a", "b", "c"), holds(imp(imp("a", imp("b", "c")),
  imp(imp("a", "b"), imp("a", "c")))));
const ax3 = pi(params("a", "b"), holds(imp(imp(not("a"), not("b")), imp("b", "a"))));
const mp = pi(params("a", "b"), arrow(holds(imp("a", "b")), arrow(holds("a"), holds("b"))));
const theory = [
  ["W", u0], ["Pr", arrow("W", u0)], ["imp", arrow("W", arrow("W", "W"))], ["not", arrow("W", "W")],
  ["ax_1", ax1], ["ax_2", ax2], ["ax_3", ax3], ["ax_mp", mp], ["inhabited", "W"],
];
export const theoryParameters = theory.map(([name]) => name);

// Independent translation of this fixed specification. The declaration
// digest ties the transcription to the reviewed MM0 source, including axioms.
export function tutorialClassifier(spec) {
  assert.equal(sha256(spec), tutorial.spec, "Public MM0 specification differs from the pinned tutorial");
  return encode(pi([...theory, ["A", "W"]], holds(imp("A", "A"))));
}
