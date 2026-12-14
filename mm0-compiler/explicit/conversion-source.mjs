// Canonical MMB v1 declaration fields. Descriptor and unifier offsets can alias.
import {constants as bufferLimits} from "node:buffer";
import {budget} from "../verification.mjs";
import {cursor} from "./nonbinding.mjs";
import {binaryDescriptor,pack} from "./scope.mjs";
export function need(ok,message) { if (!ok) throw new Error(message); }
export const token=(op,arg)=>64*arg+op;

function words(bytes,start,limit,exact=false) {
  const stream=cursor(bytes,start,limit), xs=[];
  for (;;) {
    const [op,n]=stream.next();
    if (!op) {
      need(!n && (!exact || stream.at===limit),"Invalid MMB terminator");
      return {xs,end:stream.at};
    }
    xs.push(token(op,n));
  }
}

// MMB uses absolute offsets. Each descriptor and unifier extent is checked
// against the supplied buffer, independent of the order of its sections.
export function directory(bytes) {
  need(bytes.length>=40 && bytes.readUInt32LE(0)===0x42304d4d && bytes[4]===1,"Expected MMB v1");
  const ns=bytes[5], no=bytes.readUInt32LE(8), nr=bytes.readUInt32LE(12);
  const ot=bytes.readUInt32LE(16), rt=bytes.readUInt32LE(20), pt=bytes.readUInt32LE(24);
  need(40+ns<=bytes.length && ot+8*no<=bytes.length && rt+8*nr<=bytes.length && pt<=bytes.length,"Invalid MMB tables");
  const signatures=new Map(),unifiers=new Map();
  let s=0,o=0,r=0;
  function signature(pos,n,end) {
    need(pos+8*n<=end,"Invalid formal descriptor extent");
    const key=pos+","+n;
    if(!signatures.has(key)) signatures.set(key,Array.from({length:n},(_,i)=>pack(binaryDescriptor(bytes,pos+8*i))));
    return signatures.get(key);
  }
  function schema(pos,end) {
    if(!unifiers.has(pos)) unifiers.set(pos,words(bytes,pos,end));
    return unifiers.get(pos);
  }
  function read(kind) {
    if(kind===4) {
      need(s<ns,"Invalid sort declaration");
      return {kind,flags:bytes[40+s++]};
    }
    if(kind===5 || kind===13) {
      need(o<no,"Unknown operator");
      const entry=ot+8*o++, n=bytes.readUInt16LE(entry), d=bytes.readUInt32LE(entry+4);
      const def=Boolean(bytes[entry+2]&128);
      need(!bytes[entry+3] && (def || kind===5),"Invalid operation");
      const ds=signature(d,n,bytes.length),rpos=d+8*n;
      const result=signature(rpos,1,bytes.length)[0];
      need(Number(result&255n)===(bytes[entry+2]&127),"Wrong operation result sort");
      const value=def?schema(rpos+8,bytes.length):null;
      return {kind,ds,result,body:value?.xs??null,entry,begin:d,end:value?.end??rpos+8};
    }
    need([2,6,14].includes(kind) && r<nr,"Invalid assertion declaration");
    const entry=rt+8*r++,n=bytes.readUInt16LE(entry),d=bytes.readUInt32LE(entry+4);
    const ds=signature(d,n,bytes.length),value=schema(d+8*n,bytes.length);
    return {kind,ds,schema:value.xs,entry,begin:d,end:value.end};
  }
  return {pt,count:ns+no+nr,read};
}

export function* sourceRows(bytes) {
  const {pt,count,read}=directory(bytes);
  need(bytes.length>=45 && pt+5<=bytes.length,"Invalid MMB proof extent");
  if (!count) need(bytes[pt]===0,"Incomplete conversion MMB");
  const input=cursor(bytes,pt,bytes.length-4);
  for(let i=0;i<count;++i) {
    const at=input.at,[kind,size]=input.next(),end=at+size;
    need(input.at<=end && end+5<=bytes.length,"Invalid declaration extent");
    const row=read(kind);
    if(kind===2 || kind===6 || kind===14) row.program=kind===2?null:words(bytes,input.at,end,true).xs;
    else if(!row.body) need(input.at===end,"Unexpected declaration proof");
    input.at=end;
    if(i+1===count) need(bytes[input.at]===0,"Incomplete conversion MMB");
    yield row;
  }
}


// Keep the original table image when it precedes the proof. Other legal
// layouts are relocated: copy each used data byte once, keep overlapping
// views, and write one 8-byte pointer record per operation or assertion.
export function tableImage(bytes,rows) {
  const pt=bytes.readUInt32LE(24),ot=bytes.readUInt32LE(16),rt=bytes.readUInt32LE(20);
  if(40+bytes[5]<=pt && ot+8*bytes.readUInt32LE(8)<=pt && rt+8*bytes.readUInt32LE(12)<=pt &&
     rows.every(r=>r.entry===undefined || r.end<=pt)) {
    const table=bytes.subarray(0,pt);
    // Clear the optional debug pointer only if its octets are not also
    // declaration data. MMB permits two views of the same physical span.
    const indexUsed=rows.some(r=>r.entry!==undefined &&
      (r.begin<40 && r.end>32 || r.entry<40 && r.entry+8>32));
    if(indexUsed || bytes.readBigUInt64LE(32)===0n) return table;
    const stable=Buffer.from(table);stable.writeBigUInt64LE(0n,32);return stable;
  }
  const ops=rows.filter(r=>r.kind===5 || r.kind===13),laws=rows.filter(r=>[2,6,14].includes(r.kind));
  const ns=rows.length-ops.length-laws.length,termTable=Math.ceil((40+ns)/8)*8;
  const lawTable=termTable+8*ops.length,headerSize=lawTable+8*laws.length;
  const maxDirectory=Math.min(0xffffffff,bufferLimits.MAX_LENGTH);
  budget(headerSize,maxDirectory,"Relocated MMB directory");
  const header=Buffer.alloc(headerSize);
  bytes.copy(header,0,0,40+ns);header[5]=ns;
  for(const [offset,value] of [[8,ops.length],[12,laws.length],[16,termTable],[20,lawTable]]) header.writeUInt32LE(value,offset);
  header.writeBigUInt64LE(0n,32);
  const ends=new Map(),positions=new Map(),pieces=[header];
  for(const r of rows) if(r.entry!==undefined) ends.set(r.begin,Math.max(r.end,ends.get(r.begin)??0));
  let size=header.length;
  for(let i=0;i<bytes.length;) {
    if(!ends.has(i)) { ++i; continue; }
    const start=i;let end=ends.get(i);
    const padding=(start-size%8+8)%8;
    if(padding) { pieces.push(Buffer.alloc(padding));size+=padding; }
    for(;i<end;++i) if(ends.has(i)) {
      positions.set(i,size+i-start);end=Math.max(end,ends.get(i));
    }
    size+=end-start;budget(size,maxDirectory,"Relocated MMB directory");
    pieces.push(bytes.subarray(start,end));
  }
  for(const [records,offset] of [[ops,termTable],[laws,lawTable]]) records.forEach((r,i)=>{
    const dest=offset+8*i;bytes.copy(header,dest,r.entry,r.entry+4);header.writeUInt32LE(positions.get(r.begin),dest+4);
  });
  header.writeUInt32LE(size,24);
  return Buffer.concat(pieces,size);
}
