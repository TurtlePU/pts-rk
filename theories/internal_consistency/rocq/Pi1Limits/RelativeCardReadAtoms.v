(** The three exact full-NAT graph comparisons used by single-cut readback.
    The operation may produce any set equinumerous to the ordinal output. *)
From Hw Require Import Theories Syntax HSetoidSemantics HFullNatGraphs
 RelationalInterpretation HInterpretation EAInterpretation FullNATInterpretation.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery
 RelativeCardCore RelativeCardZero RelativeCardTerms RelativeCardValues RelativeCardAtoms
 RelativeCardIdentity RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness
 RelativeCardScheme RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardLogical RelativeMatrix.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation eqc := (RelativeCardZero.equivalent B M).
Local Abbreviation unary := (RelativeCardTerms.unary B M).
Variables l r : hs_carrier M.
Local Abbreviation binary := (RelativeCardTerms.binary B M l r).
Definition unary_result f a b := J(exists z,unary f a z /\ eqc z b).
Definition binary_result f a b c := J(exists z,binary f a b z /\ eqc z c).
Record graphs : Prop := {
 exponent : forall v,N(v 0)->N(v 1)->
  (reads v h_full_nat_exp_template <-> unary_result 1 (v 0)(v 1));
 addition : forall v,N(v 0)->N(v 1)->N(v 2)->
  (reads v h_full_nat_add_template <-> binary_result 0 (v 0)(v 1)(v 2));
 multiplication : forall v,N(v 0)->N(v 1)->N(v 2)->
  (reads v h_full_nat_mul_template <-> binary_result 1 (v 0)(v 1)(v 2))
}.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation E := (RelativeHLogic.eqv B M).
Local Abbreviation refl := (RelativeHLogic.refl B M hm).
Local Abbreviation sym := (RelativeHLogic.sym B M hm).
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation calc := (RelativeCardSchemeTerms.calc B M l r).
Variables (cl:core l)(cr:core r)(apart:E l r->B).
Local Abbreviation values := (RelativeCardLogical.at_values B M hm l r cl cr apart).
Local Abbreviation matrix := RelativeMatrix.matrix.
Local Abbreviation Hread v p := (reads v (matrix p)).
Local Abbreviation EA v p := (holds v (ea_superexp_translation p)).

Lemma equality v i j (ok:valid v)(ni:N(v i))(nj:N(v j)):
 EA v (Eq(Var i)(Var j)) <-> Hread v (Eq(Var i)(Var j)).
Proof.
 change (RelativeCardSchemeTruth.atom B M l r false v (Var i)(Var j) <-> E(v i)(v j)).
 rewrite(values false v ok (Var i)(Var j)(v i)(v j)(refl _)(refl _)).
 exact(RelativeCardOrdinalTests.equality B M hm _ _ ni nj).
Qed.
Lemma zero_at v i (ok:valid v):
 EA v (Rel1 0 (Var i)) <-> Hread v (Rel1 0 (Var i)).
Proof.
 change(holds v(Eq(Var i)zero) <-> RelativeCardOrdinals.empty_set B M (v i)).
 split.
 - intros h x member. apply(RelativeCardSchemeTerms.total B M hm l r cl cr v zero ok).
   intros[z [cz empty]]. exact(proj1(RelativeCardZero.empty_equiv B M (v i) z empty)
     (proj1(values false v ok (Var i)zero(v i)z(refl _)empty)h) x member).
 - intro empty. apply(proj2(values false v ok (Var i)zero(v i)(v i)(refl _)empty)).
   exact(RelativeCardIdentity.reflexive B M hm _ (ok i)).
Qed.
Lemma order_at v i j (ok:valid v):
 EA v (Rel2 0 (Var i)(Var j)) <-> RelativeCardZero.below B M (v i)(v j).
Proof. exact(values true v ok (Var i)(Var j)(v i)(v j)(refl _)(refl _)). Qed.
Lemma order v i j (ok:valid v)(ni:N(v i))(nj:N(v j)):
 EA v (Rel2 0 (Var i)(Var j)) <-> Hread v (Rel2 0 (Var i)(Var j)).
Proof.
 rewrite order_at by exact ok.
 transitivity(RelativeCardOrdinalTests.ordinal_le B M (v i)(v j)).
 - apply RelativeCardOrdinalTests.order;assumption.
 - symmetry;apply RelativeHLogic.alternative.
Qed.
Lemma unary_at v f i j :
 holds v(Eq(Fn1 f(Var i))(Var j)) <-> unary_result f (v i)(v j).
Proof.
 split;intros row deny.
 - apply row;intros[z [out [computed [alias same]]]]. apply computed;intros[x [input op]].
   apply deny;exists z;split.
   + exact(RelativeCardValues.unary_move B M hm f x (v i) z (sym _ _ input) op).
   + exact(RelativeCardAtoms.eq_move B M hm z out z (v j)(refl z)(sym _ _ alias)same).
 - apply row;intros[z [op same]]. apply deny;exists z,(v j);split.
   + apply RelativeR.unit;exists(v i);split;[apply refl|exact op].
   + split;[apply refl|exact same].
Qed.
Lemma successor v i j (ni:N(v i))(nj:N(v j)):
 EA v (Rel2 1 (Var i)(Var j)) <-> Hread v (Rel2 1 (Var i)(Var j)).
Proof.
 change(holds v(Eq(Fn1 0(Var i))(Var j)) <-> reads v(Theories.successor(Var i)(Var j))).
 rewrite unary_at,RelativeCardOrdinals.succ_read.
 exact(RelativeCardOrdinalWitness.successor B M hm _ _ ni nj).
Qed.
Lemma binary_at v f i j k :
 holds v(Eq(Fn2 f(Var i)(Var j))(Var k)) <-> binary_result f (v i)(v j)(v k).
Proof.
 split;intros row deny.
 - apply row;intros[z [out [computed [alias same]]]]. apply computed;intros[x [y [left [right op]]]].
   apply deny;exists z;split.
   + exact(RelativeCardValues.binary_move B M hm f l r x y (v i)(v j) z
       (sym _ _ left)(sym _ _ right)op).
   + exact(RelativeCardAtoms.eq_move B M hm z out z (v k)(refl z)(sym _ _ alias)same).
 - apply row;intros[z [op same]]. apply deny;exists z,(v k);split.
   + apply RelativeR.unit;exists(v i),(v j);split;[apply refl|split;[apply refl|exact op]].
   + split;[apply refl|exact same].
Qed.
Variable agreements : graphs.
Lemma exp_at v i j (ni:N(v i))(nj:N(v j)):
 EA v (Rel2 2 (Var i)(Var j)) <-> Hread v (Rel2 2 (Var i)(Var j)).
Proof.
 change(holds v(Eq(Fn1 1(Var i))(Var j)) <-> reads v(instantiate2 h_full_nat_exp_template (Var i)(Var j))).
 unfold instantiate2;rewrite RelativeHLogic.substitution,unary_at.
 symmetry;apply(exponent agreements);assumption.
Qed.
Lemma binary_graph v f i j k (ni:N(v i))(nj:N(v j))(nk:N(v k)):
 EA v (Rel3 f (Var i)(Var j)(Var k)) <-> Hread v (Rel3 f (Var i)(Var j)(Var k)).
Proof.
 destruct f as[|f].
 - change(holds v(Eq(Fn2 0(Var i)(Var j))(Var k)) <->
     reads v(instantiate3 h_full_nat_add_template (Var i)(Var j)(Var k))).
   unfold instantiate3;rewrite RelativeHLogic.substitution,binary_at.
   symmetry;apply(addition agreements);assumption.
 - change(holds v(Eq(Fn2 1(Var i)(Var j))(Var k)) <->
     reads v(instantiate3 h_full_nat_mul_template (Var i)(Var j)(Var k))).
   unfold instantiate3;rewrite RelativeHLogic.substitution,binary_at.
   symmetry;apply(multiplication agreements);assumption.
Qed.
End Objects.
Print Assumptions equality.
Print Assumptions zero_at.
Print Assumptions successor.
Print Assumptions exp_at.
Print Assumptions binary_graph.
