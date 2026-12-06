(** Successor ordinals and their rank credit, using the original relative
    natural domain. Existences stay under J at the point where they arise. *)
From Hw Require Import Syntax Theories HSetoidSemantics HInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets RelativeCardInduction.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation X := (hs_carrier M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation sub := (RelativeCardSets.included B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation nat_obj := (RelativeDomain.natural B M).
Local Abbreviation rank := (RelativeDomain.rank B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Definition empty_set (a:X) := forall x, R x a -> B.
Definition successor a b := forall x, R x b <-> J (E x a \/ R x a).
Definition natural_core x := nat_obj x /\ forall n, rank n x.

Lemma transfer x y z (xy:E x y) : R x z <-> R y z.
Proof. exact (RelativeHLogic.mem_congr B M hm x y z z xy (refl z)). Qed.
Lemma superset a : sub a (V a).
Proof. exact (proj2 (proj1 (RelativeCardInduction.all_founded B M hm a))). Qed.
Lemma level_trans a : RelativeDomain.transitive B M (V a).
Proof. exact (proj1 (proj1 (RelativeCardInduction.all_founded B M hm a))). Qed.
Lemma v_subset x y a : R y (V a) -> sub x y -> R x (V a).
Proof.
  intros member xy reject. apply (proj1 (RelativeCardSets.hierarchy B M hm a y) member).
  intros [c [ca yc]]. apply (proj2 (RelativeCardSets.hierarchy B M hm a x));[|exact reject].
  apply RelativeR.unit. exists c;split;[exact ca|intros z zx;apply yc,xy,zx].
Qed.
Lemma rank_hierarchy n : forall x, rank n x -> rank n (V x).
Proof.
  induction n as [|n ih];intros x high;[apply refl|].
  intro no. apply high. intros [y [xy hy]]. apply no. exists (V y);split.
  - exact (RelativeCardSets.hierarchy_edge B M hm x y xy).
  - exact (ih y hy).
Qed.
Lemma rank_subset n a b : sub a b -> rank n b -> rank n a.
Proof.
  destruct n as [|n];intros ab high;[apply refl|]. intro no. apply high.
  intros [y [edge hy]]. apply no. exists (V y). split;[|apply rank_hierarchy,hy].
  apply (v_subset a b y (superset y b edge)),ab.
Qed.
Lemma succ_read a b v : reads v (Theories.successor a b) <->
  successor (hs_term_denote M v a) (hs_term_denote M v b).
Proof.
  unfold Theories.successor, successor.
  assert (view : forall x, reads (hs_extend M x v)
    (Iff (mem (Var 0)(ren_term S b))
      (Or (Eq (Var 0)(ren_term S a)) (mem (Var 0)(ren_term S a)))) <->
    (R x (hs_term_denote M v b) <-> J (E x (hs_term_denote M v a) \/ R x (hs_term_denote M v a)))).
  { intro x. unfold Iff. rewrite RelativeHLogic.conjunction.
    cbn [RelativeRecovery.interpret]. fold (RelativeRecovery.interpret B M).
    change ((R x (hs_term_denote M (hs_extend M x v) (ren_term S b)) ->
      reads (hs_extend M x v) (Or (Eq (Var 0)(ren_term S a)) (mem (Var 0)(ren_term S a)))) /\
      (reads (hs_extend M x v) (Or (Eq (Var 0)(ren_term S a)) (mem (Var 0)(ren_term S a))) ->
      R x (hs_term_denote M (hs_extend M x v) (ren_term S b))) <-> (R x (hs_term_denote M v b) <-> J (E x (hs_term_denote M v a) \/ R x (hs_term_denote M v a)))).
    rewrite RelativeHLogic.alternative. cbn [RelativeRecovery.interpret hs_formula_denote mem hs_term_denote].
    now rewrite !hs_term_denote_ren. }
  split;intros all x;apply view,all.
Qed.
Lemma self_in_successor a b (s:successor a b) : R a b.
Proof. apply s,RelativeR.unit. left;apply refl. Qed.
Lemma succ_bound a b c (ac:R a c) (s:successor a b) : sub b (V c).
Proof.
  intros x xb no. apply (proj1 (s x) xb). intros [eq|xa].
  - apply (proj2 (transfer x a (V c) eq));[apply superset,ac|exact no].
  - exact (level_trans c a (superset c a ac) x xa no).
Qed.
Lemma succ_exists a c (ac:R a c) : J (exists b,successor a b).
Proof.
  pose (P := fun x => J (E x a \/ R x a)).
  assert (def : RelativeCardSets.definable B M P).
  { exists (Or (Eq (Var 0)(Var 1)) (mem (Var 0)(Var 1))),(fun _ => a).
    split;[reflexivity|intro x;apply RelativeHLogic.alternative]. }
  intro no. apply (RelativeCardSets.separation B M hm (V c) P def).
  intros [b hb]. apply no. exists b. intro x. rewrite hb. split;[tauto|].
  intro h;split;[|exact h]. intros reject. apply h. intros [eq|xa].
  - exact (proj2 (transfer x a (V c) eq) (superset c a ac) reject).
  - exact (level_trans c a (superset c a ac) x xa reject).
Qed.
Lemma succ_rank n a b (s:successor a b) : rank (S n) a -> rank n b.
Proof.
  intro high. apply (proj1 (RelativeDomain.rank_read B M n (fun _=>b))),RelativeHLogic.stable.
  intro no. apply high. intros [c [ac hc]]. apply no.
  apply (proj2 (RelativeDomain.rank_read B M n (fun _=>b))).
  exact (rank_subset n b (V c) (succ_bound a b c ac s) (rank_hierarchy n c hc)).
Qed.
Lemma empty_nat a (empty:empty_set a) : nat_obj a.
Proof.
  split.
  - split;[intros y ya z zy no;exact (empty y ya)|intros y ya z zy u uz no;exact (empty y ya)].
  - intros y [ya|eq].
    + apply RelativeHLogic.stable. intro no. exact (empty y ya).
    + apply RelativeHLogic.alternative,RelativeR.unit. right.
      intros z zy. apply (empty z).
      exact (proj1 (RelativeHLogic.mem_congr B M hm z z y a (refl z) eq) zy).
Qed.
Lemma succ_nat a b (na:nat_obj a) (s:successor a b) : nat_obj b.
Proof.
  destruct na as [[ta children] outcomes].
  assert (inside : forall x, R x a -> R x b) by (intros x xa;apply s,RelativeR.unit;now right).
  split.
  - split.
    + intros y yb z zy no. apply (proj1 (s y) yb). intros [eq|ya].
      * apply (inside z);[exact (proj1 (RelativeHLogic.mem_congr B M hm z z y a (refl z) eq) zy)|exact no].
      * exact (inside z (ta y ya z zy) no).
    + intros y yb z zy u uz no. apply (proj1 (s y) yb). intros [eq|ya].
      * pose proof (RelativeHLogic.mem_congr B M hm z z y a (refl z) eq) as zz.
        exact (proj2 (RelativeHLogic.mem_congr B M hm u u y a (refl u) eq) (ta z (proj1 zz zy) u uz) no).
      * exact (children y ya z zy u uz no).
  - intros y [yb|eq].
    + apply RelativeHLogic.stable. intro no. apply (proj1 (s y) yb). intros step. apply no,outcomes.
      destruct step;auto.
    + apply (proj2 (RelativeDomain.proper B M hm RelativeDomain.outcome (fun _=>y)(fun _=>b)(fun _=>eq))).
      apply RelativeHLogic.alternative,RelativeR.unit. left.
      apply RelativeHLogic.existential,RelativeR.unit. exists a. apply RelativeHLogic.conjunction. split.
      * apply RelativeDomain.ordinal_read. split;assumption.
      * apply succ_read. exact s.
Qed.
Theorem successor_core a (ca:natural_core a) : J (exists b,successor a b /\ natural_core b).
Proof.
  destruct ca as [na high]. intro no. apply (high 1). intros [c [ac _]].
  apply (succ_exists a c ac). intros [b hb]. apply no. exists b. split;[exact hb|].
  split;[exact (succ_nat a b na hb)|intro n;apply (succ_rank n a b hb),(high (S n))].
Qed.
End Objects.
Print Assumptions successor_core.
