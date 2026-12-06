(** Actual Kuratowski ordered pairs, with a two-powerset bound independent
    of the pair witnesses. The formula readers use the published H syntax. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidScopedSemantics.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardOrdinals RelativeCardCore RelativeCardCompare.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation pow := (RelativeCardCore.power B M).
Local Abbreviation tm := (hs_term_denote M).
Definition pair a b p := forall x,R x p <-> J (E x a \/ E x b).
Definition opair a b p := J (exists s t,(pair a a s /\ pair a b t) /\ pair s t p).
Lemma iff_read v p q : reads v (Iff p q) <-> (reads v p <-> reads v q).
Proof. apply RelativeHLogic.conjunction. Qed.
Lemma pair_read v a b p : reads v (h_pair_formula a b p) <-> pair (tm v a) (tm v b) (tm v p).
Proof.
  unfold h_pair_formula,h_instance. rewrite RelativeHLogic.substitution. unfold h_pair_template,pair.
  split;intros all x.
  - specialize (all x). apply iff_read in all. now rewrite RelativeHLogic.alternative in all.
  - apply iff_read. rewrite RelativeHLogic.alternative. apply all.
Qed.
Lemma ordered_read v a b p : reads v (h_opair_formula a b p) <-> opair (tm v a) (tm v b) (tm v p).
Proof.
  unfold h_opair_formula,h_instance. rewrite RelativeHLogic.substitution. unfold h_opair_template,opair.
  rewrite RelativeHLogic.existential. split;intros h no;apply h.
  - intros [s body]. apply RelativeHLogic.existential in body. apply body. intros [t fields].
    apply no. exists s,t. now rewrite !RelativeHLogic.conjunction,!pair_read in fields.
  - intros [s [t fields]]. apply no. exists s. apply RelativeHLogic.existential,RelativeR.unit.
    exists t. now rewrite !RelativeHLogic.conjunction,!pair_read.
Qed.
Lemma pair_exists a b (ca:core a) (cb:core b) : J (exists p,core p /\ pair a b p).
Proof.
  intro no. apply (RelativeCardCompare.common B M hm a b ca cb). intros [d [cd [_ [ad bd]]]].
  pose (P:=fun x=>J (E x a \/ E x b)).
  assert (def:RelativeCardSets.definable B M P).
  { exists (Or (Eq (Var 0)(Var 1))(Eq (Var 0)(Var 2))),(fun i=>match i with 0=>a|_=>b end).
    split;[reflexivity|intro x;apply RelativeHLogic.alternative]. }
  apply (RelativeCardCore.comprehension B M hm d P cd def). intros [p [cp spec]]. apply no.
  exists p. split;[exact cp|]. intro x. rewrite spec. split;[tauto|]. intro h;split;[|exact h].
  intro reject. apply h. intros [eq|eq].
  - exact (proj2 (RelativeCardOrdinals.transfer B M hm x a d eq) ad reject).
  - exact (proj2 (RelativeCardOrdinals.transfer B M hm x b d eq) bd reject).
Qed.
Theorem ordered_exists a b (ca:core a) (cb:core b) : J (exists p,core p /\ opair a b p).
Proof.
  intro no. apply (pair_exists a a ca ca). intros [s [cs single]].
  apply (pair_exists a b ca cb). intros [t [ct both]].
  apply (pair_exists s t cs ct). intros [p [cp shell]]. apply no. exists p. split;[exact cp|].
  apply RelativeR.unit. exists s,t;auto.
Qed.
Lemma pair_bound a b p d pd (pwr:pow d pd) (ad:R a d) (bd:R b d) (spec:pair a b p) : R p pd.
Proof.
  apply pwr. intros x xp no. apply (proj1 (spec x) xp). intros [eq|eq].
  - exact (proj2 (RelativeCardOrdinals.transfer B M hm x a d eq) ad no).
  - exact (proj2 (RelativeCardOrdinals.transfer B M hm x b d eq) bd no).
Qed.
Lemma ordered_bound a b p d pd ppd (first:pow d pd) (second:pow pd ppd)
  (ad:R a d) (bd:R b d) (spec:opair a b p) : R p ppd.
Proof.
  intro no. apply spec. intros [s [t [[single both] shell]]].
  exact (pair_bound s t p pd ppd second (pair_bound a a s d pd first ad ad single)
    (pair_bound a b t d pd first ad bd both) shell no).
Qed.
End Objects.
Print Assumptions ordered_exists.
Print Assumptions ordered_bound.
