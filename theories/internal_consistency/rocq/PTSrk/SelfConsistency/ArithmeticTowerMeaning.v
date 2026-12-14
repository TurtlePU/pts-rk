(** Standard interpretation of the literal tower certificate. These native
    coding lemmas audit its meaning; they are not constructors of EA deductions. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticTableDigits
  ArithmeticBoundedDigits ArithmeticTowerSyntax.
Module ArithmeticTowerMeaning.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ArithmeticTableDigits.ArithmeticTableDigits ArithmeticBoundedDigits.ArithmeticBoundedDigits
  ArithmeticTowerSyntax.ArithmeticTowerSyntax.
Lemma exists_value v t A : holds v (BEx t A)<->
  exists x,x<=term_value v t /\ holds (extend x v) A.
Proof.
  cbn [BEx holds];split;intros [x [HX HA]];exists x;split;try exact HA.
  - cbn [term_value extend] in HX;rewrite shift_term_value in HX;exact HX.
  - cbn [term_value extend];rewrite shift_term_value;exact HX.
Qed.
Lemma all_value v t A : holds v (BAll t A)<->
  forall x,x<=term_value v t->holds (extend x v) A.
Proof.
  cbn [BAll holds];split;intros H x HX;apply H;
    cbn [term_value extend] in *;rewrite ?shift_term_value in *;exact HX.
Qed.
Definition step T b M i:=exists x,x<=M /\ digit T b i=x /\
  (i=0 /\ x=2 \/ exists j,j<=i /\ i=S j /\
    exists y,y<=M /\ digit T b j=y /\ x=2^y).
Local Opaque digitF.
Theorem node_exact T b M i v : holds v (node T b M i)<->
  step (term_value v T) (term_value v b) (term_value v M) (term_value v i).
Proof.
  unfold node,step.
  repeat first [progress setoid_rewrite digit_value|progress setoid_rewrite exists_value|
    progress setoid_rewrite shift_term_value|progress setoid_rewrite up3_value|
    progress cbn [holds term_value extend two]].
  tauto.
Qed.
Local Opaque node.
Theorem segment_exact h M b T v : holds v (segment h M b T)<->
  term_value v h<=term_value v M /\ term_value v b<=S (term_value v M) /\
  term_value v T<=2^((S (term_value v M))*(S (term_value v M))) /\
  forall i,i<=term_value v h->step (term_value v T) (term_value v b) (term_value v M) i.
Proof.
  unfold segment;cbn [holds BAll term_value workspace].
  setoid_rewrite node_exact.
  repeat setoid_rewrite shift_term_value;cbn [term_value extend];tauto.
Qed.
Theorem steps_exact T b M h : (forall i,i<=h->step T b M i)->
  forall i,i<=h->digit T b i=Bounds.tower i 2 /\ Bounds.tower i 2<=M.
Proof.
  intros H i;induction i as [|i IH];intro HI.
  - destruct (H 0 HI) as [x [HX [HD [[E EX]|[j [HJ [E HY]]]]]]];[cbn [Bounds.tower];lia|discriminate].
  - destruct (IH ltac:(lia)) as [DI BI].
    destruct (H (S i) HI) as [x [HX [HD [[E EX]|[j [HJ [E [y [HY [DY EX]]]]]]]]]];[discriminate|].
    assert (j=i) by lia;subst j;cbn [Bounds.tower];rewrite DI in DY;subst x;split;congruence||lia.
Qed.
Theorem tower_value h B v : holds v (tower h B)->term_value v B=Bounds.tower (term_value v h) 2.
Proof.
  unfold tower;cbn [holds];intros [M [b [T [HP HD]]]].
  apply segment_exact in HP;apply digit_value in HD.
  repeat rewrite up3_value in HP;repeat rewrite up3_value in HD;cbn [term_value extend] in HP,HD.
  destruct HP as [HM [Hb [HT HS]]].
  pose proof (proj1 (steps_exact T b M (term_value v h) HS (term_value v h) (Nat.le_refl _))) as HE.
  congruence.
Qed.
End ArithmeticTowerMeaning.
Print Assumptions ArithmeticTowerMeaning.node_exact.
Print Assumptions ArithmeticTowerMeaning.steps_exact.
Print Assumptions ArithmeticTowerMeaning.tower_value.
