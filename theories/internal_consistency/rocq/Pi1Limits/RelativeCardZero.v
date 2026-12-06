(** Empty-domain and empty-codomain tests on the original H-coded
    bijections. These give three original EA base schemes on cardinal
    representatives without assuming a model of EA. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidScopedSemantics
 HSetoidCardinalRelations HSetoidCardinalOperations HCardinalBoundedFormulas.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardCore RelativeCardOrdinals RelativeCardPairs RelativeCardTables RelativeCardTerms.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation r := (RelativeRecovery.interpret B M).
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation empty_set := (RelativeCardOrdinals.empty_set B M).
Local Abbreviation value := (RelativeCardTerms.value B M).
Local Abbreviation tm := (hs_term_denote M).
Definition equivalent a b := r (fun i:nat=>match i with 0=>a|_=>b end) hcs_equinumerous_template.
Lemma equiv_read v a b : r v (hcs_equinumerous_formula a b) <-> equivalent (tm v a)(tm v b).
Proof.
  unfold hcs_equinumerous_formula,h_instance,equivalent. rewrite RelativeHLogic.substitution.
  apply (RelativeHLogic.ext B M hcs_equinumerous_template 2 eq_refl).
  intros [|[|i]] hi;try reflexivity. lia.
Qed.
Lemma no_edge z (empty:empty_set z) v f a b (at_z:tm v f=z) : r v (hcs_edge_formula f a b) -> B.
Proof.
  unfold hcs_edge_formula,h_instance. rewrite RelativeHLogic.substitution. intro edge.
  apply RelativeHLogic.existential in edge. apply edge. intros [t fields].
  apply RelativeHLogic.conjunction in fields as [tz _]. apply (empty t). rewrite <- at_z. exact tz.
Qed.
Lemma empty_equiv a b (eb:empty_set b) : equivalent a b <-> empty_set a.
Proof.
  unfold equivalent,hcs_equinumerous_template. rewrite RelativeHLogic.existential. split.
  - intros graph x xa. apply graph. intros [f fields]. unfold hcs_bijection_template in fields.
    apply RelativeHLogic.conjunction in fields as [fn _]. unfold hcs_function_template in fn.
    apply RelativeHLogic.conjunction in fn as [_ rest]. apply RelativeHLogic.conjunction in rest as [total _].
    specialize (total x xa). apply RelativeHLogic.existential in total. apply total. intros [y body].
    apply RelativeHLogic.conjunction in body as [yb _]. exact (eb y yb).
  - intro ea. apply RelativeR.unit. exists a. unfold hcs_bijection_template,hcs_function_template.
    rewrite !RelativeHLogic.conjunction. split.
    + split.
      * intros t ta. apply RelativeHLogic.stable. intro no. exact (ea t ta).
      * split.
        -- intros x xa. apply RelativeHLogic.stable. intro no. exact (ea x xa).
        -- intros x y z edges no. apply RelativeHLogic.conjunction in edges as [edge _].
           eapply no_edge;[exact ea| |exact edge];reflexivity.
    + split.
      * intros x y z edges no. apply RelativeHLogic.conjunction in edges as [edge _].
        eapply no_edge;[exact ea| |exact edge];reflexivity.
      * intros x xb. apply RelativeHLogic.stable. intro no. exact (eb x xb).
Qed.
Definition below a b := J (exists c,RelativeCardSets.included B M c b /\ equivalent a c).
Lemma order_read v a b : r v (h_instance hcs_order_template (cons a (cons b nil))) <-> below (tm v a)(tm v b).
Proof.
  unfold h_instance. rewrite RelativeHLogic.substitution. unfold hcs_order_template,below.
  rewrite RelativeHLogic.existential. apply RelativeR.congr. split;intros [c spec];exists c.
  - now rewrite RelativeHLogic.conjunction,equiv_read in spec.
  - now rewrite RelativeHLogic.conjunction,equiv_read.
Qed.
Lemma empty_order a b (eb:empty_set b) : below a b <-> empty_set a.
Proof.
  split.
  - intros order x xa. apply order. intros [c [cb eq]]. exact (proj1 (empty_equiv a c (fun y yc=>eb y (cb y yc))) eq x xa).
  - intro ea. apply RelativeR.unit. exists b. split;[intros z zb;exact zb|apply empty_equiv;assumption].
Qed.
Lemma expression l u a b test v : r v (hcf_pair_formula l u a b test) <->
  J (exists x y,value l u a v x /\ value l u b v y /\ r (hs_extend M y (hs_extend M x v)) test).
Proof.
  unfold hcf_pair_formula. rewrite RelativeHLogic.existential.
  assert (align : forall x y,
    r (hs_extend M y (hs_extend M x v))
       (ren (fun n=>match n with 0=>1|S k=>S(S k)end) (HCardinalTermEvaluation.hce_term_template l u a)) <-> value l u a v x).
  { intros x y. rewrite RelativeCardSets.renamed. apply RelativeRecovery.interpret_ext. intros [|i];reflexivity. }
  assert (other : forall x y,
    r (hs_extend M y (hs_extend M x v))
       (ren (fun n=>match n with 0=>0|S k=>S(S k)end) (HCardinalTermEvaluation.hce_term_template l u b)) <-> value l u b v y).
  { intros x y. rewrite RelativeCardSets.renamed. apply RelativeRecovery.interpret_ext. intros [|i];reflexivity. }
  split;intros h no;apply h.
  - intros [x spec]. apply RelativeHLogic.existential in spec. apply spec. intros [y fields].
    apply no. exists x,y. now rewrite !RelativeHLogic.conjunction,align,other in fields.
  - intros [x [y fields]]. apply no. exists x. apply RelativeHLogic.existential,RelativeR.unit. exists y.
    now rewrite !RelativeHLogic.conjunction,align,other.
Qed.
Theorem successor_nonzero l u a v : r v (hcf_translate l u (Not (Eq (succ a) zero))).
Proof.
  intro equal. apply expression in equal. apply equal. intros [x [z [sx [empty same]]]].
  apply equiv_read in same. apply RelativeCardTerms.unary_value in sx. apply sx. intros [y [_ s]].
  exact (proj1 (empty_equiv x z empty) same y (RelativeCardOrdinals.self_in_successor B M hm y x s)).
Qed.
Variable l u : term.
Variable v:hs_valuation M.
Variable cl:core (tm v l).
Variable cu:core (tm v u).
Variable env:forall i,core (v i).
Theorem multiply_zero a : r v (hcf_translate l u (Eq (mul a zero) zero)).
Proof.
  apply expression. intro no.
  apply (RelativeCardTerms.total B M hm l u (mul a zero) v cl cu env). intros [x [cx row]].
  apply (RelativeCardTerms.total B M hm l u zero v cl cu env). intros [z [cz empty]].
  apply no. exists x,z. split;[exact row|]. split;[exact empty|]. apply equiv_read,(proj2 (empty_equiv x z empty)).
  intros p px. apply RelativeCardTerms.binary_value in row. apply row. intros [a' [b [va [eb rect]]]].
  apply (proj1 (rect p) px). intros [i [j [_ [jb _]]]]. exact (eb j jb).
Qed.
Theorem order_zero a : r v (hcf_translate l u (Iff (le a zero) (Eq a zero))).
Proof.
  change (r v (Iff (hcf_translate l u (le a zero)) (hcf_translate l u (Eq a zero)))).
  apply RelativeCardPairs.iff_read. split.
  all: intro row;apply expression in row;apply expression;intro no;apply row;
    intros [x [z [val [empty cmp]]]];apply no;exists x,z.
  all: split;[exact val|];split;[exact empty|].
  - apply equiv_read,(proj2 (empty_equiv x z empty)),(proj1 (empty_order x z empty)). now apply order_read in cmp.
  - apply order_read,(proj2 (empty_order x z empty)),(proj1 (empty_equiv x z empty)). now apply equiv_read in cmp.
Qed.
End Objects.
Print Assumptions successor_nonzero.
Print Assumptions multiply_zero.
Print Assumptions order_zero.
