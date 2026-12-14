(** Two arbitrary core representatives have one common transitive core
    bound. Comparison is proved for all ordinals by formula induction. *)
From Hw Require Import Theories Syntax HSetoidSemantics HInterpretation HNativeOrdinals.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardInduction RelativeCardOrdinals RelativeCardCore.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation ord := (RelativeDomain.ordinal B M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Definition compare a := ord a -> forall b, ord b -> J (R a b \/ E a b \/ R b a).
Lemma compare_read v : reads v hn_ordinal_comparison_template <-> compare (v 0).
Proof.
  unfold hn_ordinal_comparison_template,compare. split;intros all oa b ob.
  - specialize (all (proj2 (RelativeDomain.ordinal_read B M v) oa) b
       (proj2 (RelativeDomain.ordinal_read B M (hs_extend M b v)) ob)).
    apply RelativeHLogic.alternative in all. intro no. apply all. intros [ab|other].
    + apply no;now left.
    + apply RelativeHLogic.alternative in other. apply other. intros cases. apply no;now right.
  - apply RelativeHLogic.alternative. intro no.
    apply (all (proj1 (RelativeDomain.ordinal_read B M v) oa) b
       (proj1 (RelativeDomain.ordinal_read B M (hs_extend M b v)) ob)).
    intros [ab|cases];apply no;[now left|right;apply RelativeHLogic.alternative,RelativeR.unit,cases].
Qed.
Lemma ordinal_member a x (oa:ord a) (xa:R x a) : ord x.
Proof. split;[apply (proj2 oa x xa)|intros y yx;apply (proj2 oa y (proj1 oa x xa y yx))]. Qed.
Lemma include_left a b (ih:forall x,R x a -> compare x) (oa:ord a) (ob:ord b) (nba:R b a -> B) : sub a b.
Proof.
  intros x xa no. apply (ih x xa (ordinal_member a x oa xa) b ob).
  intros [xb|[eq|bx]].
  - exact (xb no).
  - exact (nba (proj1 (RelativeCardOrdinals.transfer B M hm x b a eq) xa)).
  - exact (nba (proj1 oa x xa b bx)).
Qed.
Lemma compare_step a : (forall x,R x a -> compare x) -> compare a.
Proof.
  intros ih oa b ob no.
  assert (nba:R b a -> B) by (intro ba;apply no;auto).
  assert (neq:E a b -> B) by (intro eq;apply no;auto).
  pose proof (include_left a b ih oa ob nba) as inc.
  assert (def:RelativeCardSets.definable B M (fun x=>R x a -> B)).
  { exists (Not (mem (Var 0)(Var 1))),(fun _=>a);split;[reflexivity|reflexivity]. }
  apply (RelativeCardSets.separation B M hm b _ def). intros [d hd].
  assert (exists_member:J (exists c,R c d)).
  { intro none. apply neq,RelativeCardSets.extensional;[exact hm|]. intro x;split;[apply inc|].
    intros xb reject. apply none. exists x. apply (proj2 (hd x)). split;[exact xb|].
    intro xa;exact (xa reject). }
  apply exists_member. intros [x xd].
  apply (RelativeCardInduction.regularity B M hm b d (fun z hz=>proj1 (proj1 (hd z) hz)) x xd).
  intros [c [cd least]]. destruct (proj1 (hd c) cd) as [cb nca].
  assert (ac:E a c).
  { apply RelativeCardSets.extensional;[exact hm|]. intro z;split.
    - exact (include_left a c ih oa (ordinal_member b c ob cb) nca z).
    - intros zc reject. apply (least z zc),(proj2 (hd z)). split;[exact (proj1 ob c cb z zc)|].
      intro za. exact (za reject). }
  apply no;left;exact (proj2 (RelativeCardOrdinals.transfer B M hm a c b ac) cb).
Qed.
Theorem comparison a : compare a.
Proof.
  pose (v := fun _:nat=>hs_default M). apply (proj1 (compare_read (hs_extend M a v))).
  apply (RelativeCardInduction.formula_induction B M hm hn_ordinal_comparison_template v eq_refl).
  intros x ih. apply (proj2 (compare_read _)),compare_step.
  intros y yx. apply (proj1 (compare_read _) (ih y yx)).
Qed.
Theorem common a b (ca:core a) (cb:core b) :
  J (exists d, core d /\ RelativeDomain.transitive B M d /\ R a d /\ R b d).
Proof.
  intro no. apply ca. intros [alpha [ha aa]]. apply cb. intros [beta [hb bb]].
  assert (supply : forall n, RelativeCardOrdinals.natural_core B M n ->
    R a (V n) -> R b (V n) -> B).
  { intros n cn an bn. apply no. exists (V n). split.
    - exact (RelativeCardCore.hierarchy_core B M hm n (RelativeCardCore.natural_in_core B M hm n cn)).
    - split;[apply RelativeCardOrdinals.level_trans,hm|auto]. }
  apply (comparison alpha (proj1 (proj1 ha)) beta (proj1 (proj1 hb))).
  intros [ab|[eq|ba]].
  - apply (supply beta hb);[|exact bb]. apply (RelativeCardOrdinals.level_trans B M hm beta (V alpha));[|exact aa].
    exact (RelativeCardSets.hierarchy_edge B M hm alpha beta ab).
  - pose proof (hm (LFn1 0 (Var 0)(Var 1)) _ eq_refl (fun i=>match i with 0=>alpha|_=>beta end) eq) as levels.
    apply (supply beta hb);[|exact bb]. exact (proj1 (RelativeHLogic.mem_congr B M hm a a (V alpha)(V beta)
      (RelativeHLogic.refl B M hm a) levels) aa).
  - apply (supply alpha ha aa). apply (RelativeCardOrdinals.level_trans B M hm alpha (V beta));[|exact bb].
    exact (RelativeCardSets.hierarchy_edge B M hm beta alpha ba).
Qed.
End Objects.
Print Assumptions comparison.
Print Assumptions common.
