import {execFileSync} from "node:child_process";
import {writeFileSync} from "node:fs";
import {join} from "node:path";

export const reuseSpec = `strict provable sort wff;
axiom both (A:wff): $ A $ > $ A $ > $ A $;
theorem top (A:wff): $ A $ > $ A $;
`;

export function assembleReuse(work, depth) {
  const script = [
    "strict provable sort wff;",
    "axiom both (A:wff) (_l: $ A $) (_r: $ A $): $ A $;",
    "theorem d0 (A:wff) (h: $ A $): $ A $ = 'h;",
  ];
  for (let i = 1; i <= depth; i++) {
    const name = i === depth ? "pub theorem top" : "theorem d" + i;
    script.push(`${name} (A:wff) (h: $ A $): $ A $ = (focus (have 'p '(d${i - 1} h)) '(both p p));`);
  }
  const mm1 = join(work, `d${depth}.mm1`), mmb = join(work, `d${depth}.mmb`);
  writeFileSync(mm1, script.join("\n") + "\n");
  execFileSync(process.env.MM0RS || "mm0-rs", ["compile", "--strip", "-W", mm1, mmb], {stdio: "pipe"});
  return mmb;
}
