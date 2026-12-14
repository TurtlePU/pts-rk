import { readFileSync } from "node:fs";
import { checkLets } from "./let-check.mjs";

class AllocationLimit extends Error {}
const stackLimit = error => error instanceof RangeError && /call stack/i.test(error.message);

const [checker, pages, mode] = process.argv.slice(2);
try {
  // The generated checker imports its arena. Its allocator reports a
  // refusal to grow before any access to the requested memory.
  const memory = new WebAssembly.Memory({initial: 1, maximum: Number(pages)});
  const {instance} = await WebAssembly.instantiate(readFileSync(checker), {
    limits: {
      memory,
      allocationFailed() { throw new AllocationLimit(); },
    },
  });
  const pair = readFileSync(0);
  function check(bytes) {
    const pointer = instance.exports.prepare(bytes.length);
    new Uint8Array(memory.buffer, pointer, bytes.length).set(bytes);
    return instance.exports.check() === 1;
  }
  let accepted = false;
  if (mode === "split-lets") {
    try { accepted = checkLets(pair, check) === true; }
    catch (error) {
      if (!(error instanceof AllocationLimit || stackLimit(error))) throw error;
    }
  }
  if (!accepted) accepted = check(pair);
  process.exitCode = accepted ? 0 : 1;
} catch (error) {
  if (error instanceof AllocationLimit) process.exitCode = 2;
  else if (stackLimit(error)) process.exitCode = 3;
  else {
    console.error(error.message);
    process.exitCode = 4;
  }
}
