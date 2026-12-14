From Stdlib Require Import Arith.PeanoNat List Bool.
From PTSrk.ExplicitPTS Require Import NetPortBalanced RAMPortGraph RAMPortInjection PRAMPortBook
 PRAMFiniteVerifier PRAMFiniteOutput PRAMFinitePairs PRAMFiniteBoundary PRAMPortSerial.

(** A finite Lafont signature is chosen once for each certificate format
    and word-width multiplier. Its ordinary parallel reductions end at
    the designated wire with a Boolean word. *)
Theorem verification mode c:2<=c->exists a C d P e,
 (forall s,In s(PRAMFiniteVerifier.labels a mode c)) /\
 rules_well_formed(PRAMFiniteVerifier.positive a mode c)(PRAMFiniteVerifier.arity a mode c)
 (PRAMFiniteVerifier.table a mode c)(PRAMPortBook.bound a mode c) /\
 (forall x y g,PRAMFiniteVerifier.table a mode c x y=Some g->PRAMFiniteVerifier.table a mode c y x=None) /\
 (forall out,PRAMFiniteOutput.observe a mode c(place(PRAMFiniteVerifier.code a mode c)(PRAMPortSerial.result out))=Some out) /\
 PRAMFiniteVerifier.balanced a mode c P e /\ PRAMFiniteVerifier.serial a mode c C d.
Proof.
 intros W;destruct(NetPortBalanced.balanced_rate mode c)as [a[P[e Bank]]];
 destruct(PRAMFiniteVerifier.endpoints a mode c P e W Bank)as [K[Balanced Serial]];
 exists a,K,(S e),P,e;split;[apply PRAMFiniteVerifier.finite|split;[apply PRAMFiniteVerifier.signature|split;[eapply PRAMFinitePairs.orientation;apply PRAMFiniteVerifier.signature|split;[apply PRAMFiniteOutput.readback|auto]]]].
Qed.
