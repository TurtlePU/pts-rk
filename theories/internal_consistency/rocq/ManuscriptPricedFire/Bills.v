(** Price the two real product projections and the accompanying retyping
    of the argument against the original application. *)
From Stdlib Require Import Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPricedReturn Require Heights Payment.
From ManuscriptPricedErasure Require Price.
From ManuscriptPricedGeneration Require Domain State SpinePrice.
From ManuscriptHitPricedProjection Require Inputs Join Transfer.
From ManuscriptArithmeticDecoration Require Storage.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation scale := Heights.scale.

Lemma widen G i j x t (order:i<=j) (cost:le G t(scale i x)):le G t(scale j x).
Proof. eapply transitive;[exact cost|apply Heights.grow;exact order]. Qed.

Lemma projection G i x g h (room:7<=i)(pos:le G(Succ Zero)x)
 (field:le G g(scale i x))(key:le G h(scale i x)):
 le G(Join.height g h)(scale (7+i) x).
Proof.
 assert(s:le G(Join.side_height g)(scale (S i) x)).
 { apply Heights.steps;[eapply Nat.le_trans with(m:=2^7);[vm_compute;lia|apply Nat.pow_le_mono_r;lia]|exact pos|exact field]. }
 pose(m:=Heights.times G 16 4 i x h ltac:(vm_compute;lia) key).
 apply Payment.steps;[lia|lia|exact pos|].
 apply Payment.steps;[lia|lia|exact pos|].
 apply Heights.add;[eapply widen;[|exact s];lia|exact m].
Qed.

Theorem compared G x (pos:le G(Succ Zero)x):le G(State.bill x)(scale 25 x).
Proof.
 pose(start:=Heights.start G x).
 pose(next:=Heights.steps G 1 0 x x ltac:(vm_compute;lia) pos start).
 pose(raw:=Heights.times G 256 8 1 x (Succ x) ltac:(vm_compute;lia) next).
 assert(side:le G(Inputs.height x)(scale 10 x))by(exact(Payment.steps G 9 9 x _ ltac:(lia) ltac:(lia) pos raw)).
 assert(spine:le G(SpinePrice.height x)(scale 10 x))by(exact(Payment.steps G 7 9 x _ ltac:(lia) ltac:(lia) pos raw)).
 pose(domain:=projection G 10 x _ _ ltac:(lia) pos side spine).
 pose(body:=Payment.steps G 1 17 x _ ltac:(lia) ltac:(lia) pos domain).
 exact(projection G 18 x _ _ ltac:(lia) pos (widen G 10 18 x _ ltac:(lia) side) body).
Qed.

Theorem operand G x (pos:le G(Succ Zero)x):
 le G (Domain.height(Add x(State.bill x)))(scale 27 x).
Proof.
 apply Payment.steps;[lia|lia|exact pos|].
 apply Heights.add;[eapply widen;[|apply Heights.start];lia|apply compared,pos].
Qed.
Print Assumptions compared.
Print Assumptions operand.
