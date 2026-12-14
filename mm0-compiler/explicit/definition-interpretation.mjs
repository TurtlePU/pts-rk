// Emit the canonical interpretation selected by an authenticated MMB. A
// recipient can pin this separately reviewed public input to the certificate.
import {resolvePublic,symbolicPublic} from "./symbolic-public.mjs";
import {definitionInterpretation} from "./conversion.mjs";
import {readBounded,releaseLimits,VerificationLimit,verifySource} from "../verification.mjs";
try {
  const [spec,input,theorem,...extra]=process.argv.slice(2);
  if (!theorem || extra.length) throw new Error("Usage: node definition-interpretation.mjs SPEC.mm0 PROOF.mmb THEOREM");
  const pub=resolvePublic(spec).bytes;
  const bytes=readBounded(input,releaseLimits().input); verifySource(pub,bytes,true);
  process.stdout.write(definitionInterpretation(symbolicPublic(pub,theorem,true,true),bytes));
} catch(e) { console.error(e.message); process.exitCode=e instanceof VerificationLimit?2:1; }
