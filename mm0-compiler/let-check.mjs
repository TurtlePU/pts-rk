// Index the ends of the subterms of one annotated prefix term.
function indexTerm(bytes, ends, at) {
  const parents = [];
  while (at < bytes.length) {
    const start = at;
    const tag = bytes[at++];
    if (tag >= 2 && tag <= 4) {
      parents.push(start);
      continue;
    }
    if (tag === 0) {
      const end = bytes.indexOf(0, at);
      if (end < 0) return 0;
      at = end + 1;
    } else if (tag === 1 && at + 4 <= bytes.length) at += 4;
    else return 0;
    ends[start] = at;
    while (parents.length) {
      const parent = parents.at(-1);
      const firstChildEnded = ends[parent] !== 0;
      ends[parent] = at;
      if (!firstChildEnded) break;
      parents.pop();
    }
    if (!parents.length) return at;
  }
  return 0;
}

export function classifierOffset(bytes) {
  return indexTerm(bytes, new Uint32Array(bytes.length), 0);
}

// Insert the let binders between the public context and the classifier.
function raise(bytes, ends, start, by) {
  const copy = Buffer.from(bytes.subarray(start, ends[start]));
  const todo = [[start, 0]];
  while (todo.length) {
    const [at, cutoff] = todo.pop();
    const tag = bytes[at];
    if (tag === 1) {
      const index = bytes.readUInt32LE(at + 1);
      if (index >= cutoff) {
        if (index + by > 0xffffffff) return null;
        copy.writeUInt32LE(index + by, at + 1 - start);
      }
    } else if (tag >= 2) {
      todo.push([ends[at + 1], cutoff + (tag === 2 ? 0 : 1)], [at + 1, cutoff]);
    }
  }
  return copy;
}

const lambda = Buffer.from([3]);
const product = Buffer.from([4]);

// Check each (λ x : A. body) value under the preceding context. A successful
// stock check of λΓ.value at ΠΓ.A gives Γ ⊢ value : A. At the leaf check
// λΓ,x₁,…,xₙ.body against ΠΓ,x₁,…,xₙ.↑ⁿK. Applying the annotated lets
// from inside out then gives Γ ⊢ t : K by abstraction and application.
// The raise is essential: the requested type has no free let variables.
export function checkLets(bytes, check) {
  const ends = new Uint32Array(bytes.length);
  let t = 0, k = indexTerm(bytes, ends, 0);
  if (!k || indexTerm(bytes, ends, k) !== bytes.length) return null;
  const domains = [];
  const sub = at => bytes.subarray(at, ends[at]);
  while (bytes[t] === 3 && bytes[k] === 4 && sub(t + 1).equals(sub(k + 1))) {
    domains.push(sub(t + 1));
    t = ends[t + 1];
    k = ends[k + 1];
  }

  function judgment(value, type) {
    const chunks = [];
    for (const domain of domains) chunks.push(lambda, domain);
    chunks.push(value);
    for (const domain of domains) chunks.push(product, domain);
    chunks.push(type);
    return check(Buffer.concat(chunks));
  }

  let lets = 0;
  while (bytes[t] === 2 && bytes[t + 1] === 3) {
    const domain = t + 2;
    const argument = ends[t + 1];
    if (!judgment(sub(argument), sub(domain))) return false;
    domains.push(sub(domain));
    t = ends[domain];
    lets += 1;
  }
  if (!lets) return null;
  const type = raise(bytes, ends, k, lets);
  return type && judgment(sub(t), type);
}
