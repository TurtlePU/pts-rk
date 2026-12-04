(** Pay the actual erasure, cuts, family comparison and final conversion
    out of the two physical child slots of a single application. *)
From Stdlib Require Import Lia PeanoNat.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassCertificateCost Require Hit Composition Double.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPricedErasure Require Price.
From ManuscriptPricedJoin Require Family.
From ManuscriptPricedLift Require Profile.
From ManuscriptPricedReturn Require Heights Shell.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation scale := Heights.scale.
Definition inputs := scale 64.
Definition erased := scale 80.
Definition written := scale 110.

Lemma steps G k i x a (small:k<=64) (enough:6<=i) (pos:le G (Succ Zero) x)
 (bound:le G a (scale i x)) : le G (Storage.steps k a) (scale (S i) x).
Proof. apply Heights.steps; [eapply Nat.le_trans; [exact small|change (2^6<=2^i);
 apply Nat.pow_le_mono_r;lia]|exact pos|exact bound]. Qed.

Theorem code G x (pos:le G (Succ Zero) x) : le G (Price.height (inputs x)) (erased x).
Proof.
 pose proof (steps G 1 64 x (inputs x) ltac:(lia) ltac:(lia) pos (reflexive _ _)) as s.
 eapply transitive; [exact (Heights.times G 256 8 65 x _ ltac:(vm_compute;lia) s)|].
 apply Heights.grow; lia.
Qed.

Lemma level G x i j a b (pos:le G (Succ Zero) x) (hi:6<=i) (same:j+4=i)
 (left:le G a (scale i x))(right:le G b (scale j x)):
 le G (Family.level a b) (scale (S (S i)) x).
Proof.
 apply steps; [lia|lia|exact pos|]. apply Heights.add; [exact left|].
 replace i with (4+j) by lia. apply Heights.times; [vm_compute;lia|exact right].
Qed.

Theorem family G x (pos:le G (Succ Zero) x):le G (Family.height (erased x)) (written x).
Proof.
 pose proof (steps G 9 80 x (erased x) ltac:(lia) ltac:(lia) pos (reflexive _ _)) as side.
 assert(first:le G (Family.first (erased x)) (scale 86 x)).
 { apply (level G x 84 80); [exact pos|lia|lia| |apply reflexive].
   eapply transitive; [exact side|apply Heights.grow;lia]. }
 assert(second:le G (Family.second (erased x)) (scale 92 x)).
 { apply (level G x 90 86); [exact pos|lia|lia| |exact first].
   eapply transitive; [exact side|apply Heights.grow;lia]. }
 eapply transitive; [apply (steps G 21 92); [lia|lia|exact pos|exact second]|apply Heights.grow;lia].
Qed.

Theorem cut G x:le G (Double.score (inputs x) (inputs x)) (written x).
Proof.
 eapply transitive with (t:=scale 68 x); [apply Heights.add|apply Heights.grow;lia].
 - apply Heights.grow;lia.
 - exact (Heights.times G 8 3 64 x _ ltac:(vm_compute;lia) (reflexive _ _)).
Qed.

Theorem account G base a g A T f u p q :
 le G (Shell.height (written (Heights.pool base p q))) (Composition.weight base (Hit.whole a g A T f u p q)).
Proof. eapply transitive; [apply (steps G 38 110); [lia|lia|apply Heights.unit|apply reflexive]|apply Heights.parent;lia]. Qed.
Print Assumptions code.
Print Assumptions family.
Print Assumptions account.
