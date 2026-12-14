(** Totality of the existing first-order cardinal term graph, with all
    intermediate representatives in the natural-indexed rank core. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics HSetoidFiniteSets
 HSetoidCardinalOperations HCardinalTermEvaluation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardSets
 RelativeCardOrdinals RelativeCardCore RelativeCardCompare RelativeCardPairs RelativeCardTables.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation R := (RelativeHLogic.member B M).
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation V := (hs_hierarchy M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation succ := (RelativeCardOrdinals.successor B M).
Local Abbreviation pow := (RelativeCardCore.power B M).
Local Abbreviation tm := (hs_term_denote M).
Definition value l r t v x := reads (hs_extend M x v) (hce_term_template l r t).

Lemma adjoin_read v a c : reads v (hcs_adjoin_formula a a c) <-> succ (tm v a) (tm v c).
Proof.
  unfold hcs_adjoin_formula,h_instance. rewrite RelativeHLogic.substitution. unfold hcs_adjoin_template.
  split;intros all x.
  - specialize (all x). apply RelativeCardPairs.iff_read in all. rewrite RelativeHLogic.alternative in all.
    split;intro h;[apply (proj1 all) in h|apply (proj2 all)];intro no;apply h;intros [k|k];apply no;auto.
  - apply RelativeCardPairs.iff_read. rewrite RelativeHLogic.alternative. specialize (all x).
    split;intro h;[apply (proj1 all) in h|apply (proj2 all)];intro no;apply h;intros [k|k];apply no;auto.
Qed.
Lemma power_read v a c : reads v (h_pow_formula a c) <-> pow (tm v a) (tm v c).
Proof.
  unfold h_pow_formula,h_instance. rewrite RelativeHLogic.substitution. unfold h_pow_template.
  split;intros all x;[specialize (all x);apply RelativeCardPairs.iff_read in all;exact all|
    apply RelativeCardPairs.iff_read,all].
Qed.
Lemma succ_total x (cx:core x) : J (exists y,core y /\ succ x y).
Proof.
  intro no. apply (RelativeCardCompare.common B M hm x x cx cx). intros [d [cd [_ [xd _]]]].
  apply (RelativeCardOrdinals.succ_exists B M hm x d xd). intros [y s]. apply no.
  exists y. split;[|exact s]. apply (RelativeCardCore.subset_core B M hm y (V d)).
  - exact (RelativeCardOrdinals.succ_bound B M hm x y d xd s).
  - exact (RelativeCardCore.hierarchy_core B M hm d cd).
Qed.
Definition unary f x y := match f with 0=>succ x y|S _=>pow x y end.
Definition binary l r f x y z := forall t,R t z <->
  match f with
  | 0=>RelativeCardTables.tagged B M l r x y t
  | S _=>RelativeCardTables.rectangle B M x y t
  end.
Lemma unary_read v f a c : reads v (hce_unary_formula f a c) <-> unary f (tm v a) (tm v c).
Proof. destruct f;[apply adjoin_read|apply power_read]. Qed.
Lemma binary_read v l r f a b c : reads v (hce_binary_formula l r f a b c) <->
  binary (tm v l)(tm v r) f (tm v a)(tm v b)(tm v c).
Proof. destruct f;[apply RelativeCardTables.coproduct_read|apply RelativeCardTables.product_read]. Qed.
Local Ltac align source :=
  let v1 := lazymatch type of source with reads ?v _ => v end in
  match goal with |- reads ?v2 ?p =>
    apply (proj1 (RelativeRecovery.interpret_ext B M p v1 v2 ltac:(intros [|i];reflexivity)));exact source end.
Lemma unary_value l r f t v y : value l r (Fn1 f t) v y <->
  J (exists x,value l r t v x /\ unary f x y).
Proof.
  unfold value. cbn [hce_term_template]. rewrite RelativeHLogic.existential.
  apply RelativeR.congr. split;intros [x spec];exists x.
  - rewrite RelativeHLogic.conjunction,RelativeCardSets.renamed,unary_read in spec.
    destruct spec as [old step]. split;[|exact step].
    align old.
  - rewrite RelativeHLogic.conjunction,RelativeCardSets.renamed,unary_read. destruct spec as [old step].
    split;[|exact step]. align old.
Qed.
Lemma binary_value l r f a b v z : value l r (Fn2 f a b) v z <->
  J (exists x y,value l r a v x /\ value l r b v y /\ binary (tm v l)(tm v r) f x y z).
Proof.
  unfold value. cbn [hce_term_template]. rewrite RelativeHLogic.existential.
  split;intros h no;apply h.
  - intros [x spec]. apply RelativeHLogic.existential in spec. apply spec. intros [y fields].
    rewrite !RelativeHLogic.conjunction,!RelativeCardSets.renamed,binary_read in fields.
    cbn [hs_term_denote] in fields. rewrite !hs_term_denote_ren in fields.
    apply no. exists x,y. destruct fields as [left [right row]]. split;[align left|]. split;[align right|exact row].
  - intros [x [y fields]]. apply no. exists x. apply RelativeHLogic.existential,RelativeR.unit. exists y.
    rewrite !RelativeHLogic.conjunction,!RelativeCardSets.renamed,binary_read.
    cbn [hs_term_denote]. rewrite !hs_term_denote_ren. destruct fields as [left [right row]]. split;[align left|]. split;[align right|exact row].
Qed.

Theorem total l r t v (cl:core (tm v l)) (cr:core (tm v r)) (env:forall i,core (v i)) :
  J (exists x,core x /\ value l r t v x).
Proof.
  induction t as [i|c|f a ih|f a ih b jh];intro no.
  - apply no. exists (v i). split;[apply env|apply RelativeHLogic.refl,hm].
  - apply (RelativeCardCore.tags B M hm (v 0) (env 0)). intros [z [one [cz [_ [empty _]]]]].
    apply no. exists z. split;[exact cz|exact empty].
  - apply ih. intros [x [cx old]].
    assert (make:J (exists y,core y /\ unary f x y)).
    { destruct f;[apply succ_total,cx|apply RelativeCardCore.powerset;assumption]. }
    apply make. intros [y [cy u]]. apply no. exists y. split;[exact cy|].
    apply unary_value,RelativeR.unit. exists x;auto.
  - apply ih. intros [x [cx ax]]. apply jh. intros [y [cy by_]].
    assert (make:J (exists z,core z /\ binary (tm v l)(tm v r) f x y z)).
    { destruct f;[apply RelativeCardTables.coproduct|apply RelativeCardTables.product];assumption. }
    apply make. intros [z [cz fields]]. apply no. exists z. split;[exact cz|].
    apply binary_value,RelativeR.unit. exists x,y;auto.
Qed.
End Objects.
Print Assumptions total.
