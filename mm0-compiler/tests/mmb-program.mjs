import assert from "node:assert/strict";

function word(op,x) {
  const n=x>65535?4:x>255?2:x?1:0, b=Buffer.alloc(1+n);
  b[0]=op+64*[0,1,2,4].indexOf(n); if(n)b.writeUIntLE(x,1,n); return b;
}
export function replaceLast(src,commands) {
  let at=src.readUInt32LE(24),start;
  while(src[at]) { start=at;const n=[0,1,2,4][src[at]>>>6];at+=src.readUIntLE(at+1,n); }
  assert.equal(src[start]%64,6);
  const proof=Buffer.concat([...commands.map(([o,i])=>word(o,i)),Buffer.of(0)]);
  let h=word(6,proof.length);
  for(;;) { const next=word(6,proof.length+h.length);if(next.length===h.length){h=next;break;}h=next; }
  return Buffer.concat([src.subarray(0,start),h,proof,Buffer.alloc(5)]);
}
