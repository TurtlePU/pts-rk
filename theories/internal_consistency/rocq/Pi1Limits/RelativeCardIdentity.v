(** The diagonal set of Kuratowski pairs is an actual bijection in the
    published H formula. Thus set equality implies cardinal equality in the core. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics
 HSetoidCardinalSets HSetoidCardinalRelations.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardPairs RelativeCardTables RelativeCardZero.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation pair := (RelativeCardPairs.pair B M).
Local Abbreviation opair := (RelativeCardPairs.opair B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation tm := (hs_term_denote M).
Definition edge f x y := J (exists t,R t f /\ opair x y t).
Definition diagonal a t := J (exists x,R x a /\ opair x x t).
Lemma edge_read v f x y : reads v (hcs_edge_formula f x y) <-> edge (tm v f)(tm v x)(tm v y).
Proof.
  unfold hcs_edge_formula,h_instance. rewrite RelativeHLogic.substitution. unfold hcs_edge_template,edge.
  rewrite RelativeHLogic.existential. apply RelativeR.congr. split;intros [t body];exists t.
  - now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read in body.
  - now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read.
Qed.
Lemma diagonal_elements u p (same:opair u u p) :
  forall z t,R z t -> R t p -> E z u.
Proof.
  intros z t zt tp no. apply same. intros [s [d [[ss dd] shell]]].
  apply (proj1 (shell t) tp). intros [eq|eq].
  - assert (zs:R z s) by exact (proj1 (RelativeHLogic.mem_congr B M hm z z t s (refl z) eq) zt).
    apply (proj1 (ss z) zs);intros [h|h];exact (h no).
  - assert (zd:R z d) by exact (proj1 (RelativeHLogic.mem_congr B M hm z z t d (refl z) eq) zt).
    apply (proj1 (dd z) zd);intros [h|h];exact (h no).
Qed.
Lemma diagonal_key u x y p (diag:opair u u p)(xy:opair x y p) : E x y.
Proof.
  intro no. apply xy. intros [s [t [[single both] shell]]].
  assert(tp:R t p) by (apply shell,RelativeR.unit;right;apply refl).
  assert(xt:R x t) by (apply both,RelativeR.unit;left;apply refl).
  assert(yt:R y t) by (apply both,RelativeR.unit;right;apply refl).
  pose proof (diagonal_elements u p diag x t xt tp) as xu.
  pose proof (diagonal_elements u p diag y t yt tp) as yu.
  exact (RelativeDomain.trans B M hm x u y xu (RelativeHLogic.sym B M hm y u yu) no).
Qed.
Lemma identity_set a (ca:core a) : J (exists f,core f /\ forall t,R t f <-> diagonal a t).
Proof.
  intro no. apply (RelativeCardTables.product B M hm a a ca ca). intros [p [cp rect]].
  assert(def:RelativeCardSets.definable B M (diagonal a)).
  { exists hcs_identity_member_template,(fun _=>a);split;[reflexivity|]. intro t.
    unfold hcs_identity_member_template,diagonal. rewrite RelativeHLogic.existential.
    apply RelativeR.congr. split;intros [x field];exists x.
    - now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read in field.
    - now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read. }
  apply (RelativeCardCore.comprehension B M hm p _ cp def). intros [f [cf spec]]. apply no.
  exists f. split;[exact cf|]. intro t. rewrite spec. split;[tauto|].
  intro diag;split;[|exact diag]. apply rect. intro deny. apply diag. intros [x [xa op]].
  apply deny;exists x,x;auto.
Qed.
Lemma identity_edge a f (spec:forall t,R t f <-> diagonal a t) x y (row:edge f x y) : E x y.
Proof.
  intro no. apply row. intros [t [tf xy]]. apply (proj1 (spec t) tf). intros [u [_ diag]].
  exact (diagonal_key u x y t diag xy no).
Qed.
Lemma identity_loop a f (ca:core a) (spec:forall t,R t f <-> diagonal a t) x (xa:R x a) : edge f x x.
Proof.
  intro no. pose proof (RelativeCardCore.member_core B M hm x a xa ca) as cx.
  apply (RelativeCardPairs.ordered_exists B M hm x x cx cx). intros [t [_ pair]].
  apply no. exists t;split;[|exact pair]. apply spec,RelativeR.unit;exists x;auto.
Qed.
Theorem reflexive a (ca:core a) : RelativeCardZero.equivalent B M a a.
Proof.
  unfold RelativeCardZero.equivalent,hcs_equinumerous_template. apply RelativeHLogic.existential.
  intro no. apply (identity_set a ca). intros [f [_ spec]]. apply no. exists f.
  unfold hcs_bijection_template,hcs_function_template. rewrite !RelativeHLogic.conjunction. split.
  - split.
    + intros t tf. apply RelativeHLogic.existential. intro deny. apply (proj1 (spec t) tf).
      intros [x [xa diag]]. apply deny;exists x. apply RelativeHLogic.conjunction;split;[exact xa|].
      apply RelativeHLogic.existential,RelativeR.unit;exists x. apply RelativeHLogic.conjunction.
      split;[exact xa|apply RelativeCardPairs.ordered_read,diag].
    + split.
      * intros x xa. apply RelativeHLogic.existential,RelativeR.unit;exists x. apply RelativeHLogic.conjunction.
        split;[exact xa|apply edge_read,(identity_loop a f ca spec x xa)].
      * intros x y z both. apply RelativeHLogic.conjunction in both as [xy xz].
        apply edge_read in xy. apply edge_read in xz.
        exact (RelativeHLogic.euclid B M hm x y z (identity_edge a f spec x y xy)(identity_edge a f spec x z xz)).
  - split.
    + intros x y z both. apply RelativeHLogic.conjunction in both as [xz yz]. apply edge_read in xz. apply edge_read in yz.
      exact (RelativeDomain.trans B M hm x z y (identity_edge a f spec x z xz)
        (RelativeHLogic.sym B M hm y z (identity_edge a f spec y z yz))).
    + intros y ya. apply RelativeHLogic.existential,RelativeR.unit;exists y. apply RelativeHLogic.conjunction.
      split;[exact ya|apply edge_read,(identity_loop a f ca spec y ya)].
Qed.
Theorem from_equality a b (ca:core a) (eq:E a b) : RelativeCardZero.equivalent B M a b.
Proof.
  unfold RelativeCardZero.equivalent. apply (proj1 (RelativeDomain.proper B M hm _ (fun _=>a) (fun i=>match i with 0=>a|_=>b end)
    ltac:(intros [|i];[apply refl|exact eq]))).
  exact (reflexive a ca).
Qed.
End Objects.
Print Assumptions reflexive.
Print Assumptions from_equality.
