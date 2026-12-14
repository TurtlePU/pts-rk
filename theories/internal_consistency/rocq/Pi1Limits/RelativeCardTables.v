(** The set representatives for cardinal product and tagged sum. Each
    operation is Separation on the second powerset of one common bound. *)
From Hw Require Import Theories Syntax HOrdinalGraphs HSetoidSemantics
 HSetoidCardinalSets HSetoidCardinalOperations.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardSets RelativeCardOrdinals RelativeCardCore RelativeCardCompare RelativeCardPairs.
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
Local Abbreviation ordered := (RelativeCardPairs.opair B M).
Local Abbreviation tm := (hs_term_denote M).
Definition rectangle a b z := J (exists x y, R x a /\ R y b /\ ordered x y z).
Definition tagged l r a b z :=
  J ((exists x,R x a /\ ordered x l z) \/ (exists y,R y b /\ ordered y r z)).
Lemma rectangle_read v : reads v hcs_product_member_template <-> rectangle (v 1)(v 2)(v 0).
Proof.
  unfold hcs_product_member_template,rectangle. rewrite RelativeHLogic.existential.
  split;intros h no;apply h.
  - intros [x spec]. apply RelativeHLogic.conjunction in spec as [xa ys].
    apply RelativeHLogic.existential in ys. apply ys. intros [y fields].
    apply RelativeHLogic.conjunction in fields as [yb op]. apply RelativeCardPairs.ordered_read in op.
    apply no. exists x,y;auto.
  - intros [x [y [xa [yb op]]]]. apply no. exists x. apply RelativeHLogic.conjunction.
    split;[exact xa|]. apply RelativeHLogic.existential,RelativeR.unit. exists y.
    apply RelativeHLogic.conjunction. split;[exact yb|apply RelativeCardPairs.ordered_read,op].
Qed.
Lemma tagged_read v : reads v hcs_coproduct_member_template <-> tagged (v 3)(v 4)(v 1)(v 2)(v 0).
Proof.
  unfold hcs_coproduct_member_template,tagged. rewrite RelativeHLogic.alternative.
  split;intros h no;apply h;intros [left|right].
  - apply RelativeHLogic.existential in left. apply left. intros [x fields]. apply no;left;exists x.
    now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read in fields.
  - apply RelativeHLogic.existential in right. apply right. intros [x fields]. apply no;right;exists x.
    now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read in fields.
  - destruct left as [x fields]. apply no;left. apply RelativeHLogic.existential,RelativeR.unit. exists x.
    now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read.
  - destruct right as [x fields]. apply no;right. apply RelativeHLogic.existential,RelativeR.unit. exists x.
    now rewrite RelativeHLogic.conjunction,RelativeCardPairs.ordered_read.
Qed.
Lemma product_read v a b c : reads v (hcs_product_formula a b c) <->
  forall z, R z (tm v c) <-> rectangle (tm v a)(tm v b) z.
Proof.
  unfold hcs_product_formula,h_instance. rewrite RelativeHLogic.substitution. unfold hcs_product_template.
  split;intros all z;[specialize (all z);apply RelativeCardPairs.iff_read in all;now rewrite rectangle_read in all|
    apply RelativeCardPairs.iff_read;rewrite rectangle_read;apply all].
Qed.
Lemma coproduct_read v a b c l r : reads v (hcs_coproduct_formula a b c l r) <->
  forall z, R z (tm v c) <-> tagged (tm v l)(tm v r)(tm v a)(tm v b) z.
Proof.
  unfold hcs_coproduct_formula,h_instance. rewrite RelativeHLogic.substitution. unfold hcs_coproduct_template.
  split;intros all z.
  - specialize (all z). apply RelativeCardPairs.iff_read in all. unfold h_instance in all. now rewrite RelativeHLogic.substitution,tagged_read in all.
  - apply RelativeCardPairs.iff_read. unfold h_instance. rewrite RelativeHLogic.substitution,tagged_read. apply all.
Qed.
Lemma within d P (cd:core d) (def:RelativeCardSets.definable B M P)
  (room:forall z,P z -> J (exists x y,R x d /\ R y d /\ ordered x y z)) :
  J (exists c,core c /\ forall z,R z c <-> P z).
Proof.
  intro no. apply (RelativeCardCore.powerset B M hm d cd). intros [pd [cp first]].
  apply (RelativeCardCore.powerset B M hm pd cp). intros [ppd [cpp second]].
  apply (RelativeCardCore.comprehension B M hm ppd P cpp def). intros [c [cc spec]].
  apply no. exists c. split;[exact cc|]. intro z. rewrite spec. split;[tauto|].
  intro hit;split;[|exact hit]. intro deny. apply (room z hit). intros [x [y [xd [yd op]]]].
  exact (RelativeCardPairs.ordered_bound B M hm x y z d pd ppd first second xd yd op deny).
Qed.
Theorem product a b (ca:core a) (cb:core b) :
  J (exists c,core c /\ forall z,R z c <-> rectangle a b z).
Proof.
  intro no. apply (RelativeCardCompare.common B M hm a b ca cb). intros [d [cd [trans [ad bd]]]].
  apply (within d (rectangle a b) cd);[| |exact no].
  - exists hcs_product_member_template,(fun i=>match i with 0=>a|_=>b end).
    split;[reflexivity|intro x;apply rectangle_read].
  - intros z hit deny. apply hit. intros [x [y [xa [yb op]]]]. apply deny.
    exists x,y. split;[exact (trans a ad x xa)|]. split;[exact (trans b bd y yb)|exact op].
Qed.
Theorem coproduct l r a b (cl:core l) (cr:core r) (ca:core a) (cb:core b) :
  J (exists c,core c /\ forall z,R z c <-> tagged l r a b z).
Proof.
  intro no. apply (RelativeCardCompare.common B M hm a b ca cb). intros [terms [ct [tr [at_ bt]]]].
  apply (RelativeCardCompare.common B M hm l r cl cr). intros [tags [cg [_ [lg rg]]]].
  apply (RelativeCardCompare.common B M hm terms tags ct cg). intros [d [cd [trans [td gd]]]].
  apply (within d (tagged l r a b) cd);[| |exact no].
  - exists hcs_coproduct_member_template,(fun i=>match i with 0=>a|1=>b|2=>l|_=>r end).
    split;[reflexivity|intro x;apply tagged_read].
  - intros z hit deny. apply hit. intros [[x [xa op]]|[y [yb op]]];apply deny.
    + exists x,l;split;[exact (trans terms td x (tr a at_ x xa))|]. split;[exact (trans tags gd l lg)|exact op].
    + exists y,r;split;[exact (trans terms td y (tr b bt y yb))|]. split;[exact (trans tags gd r rg)|exact op].
Qed.
End Objects.
Print Assumptions product.
Print Assumptions coproduct.
