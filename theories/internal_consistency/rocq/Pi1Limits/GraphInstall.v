(** Install the same finite graph certificate in every answer-relative
    interpretation. The universal prefix is opened on the actual tuple. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics HFullNatGraphs HSetoidCardinalOperations
 HFiniteMarginConsequence HFiniteMarginSemantics.
From Pi1Limits Require GraphCertificate RelativeR RelativeRecovery RelativeDomain RelativeHLogic
 RelativeCardOrdinals RelativeCardReadAtoms RelativeCardReadSingle RelativeCardReadAnchors
 RelativeCardTerms RelativeCardZero RelativeCardPairs RelativeCardTables ConstructiveMargin.
Unset Implicit Arguments.
Section Installing.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation reads:=(RelativeRecovery.interpret B M).
Local Abbreviation E:=(RelativeHLogic.eqv B M).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Local Abbreviation ext:=(hs_extend M).
Local Abbreviation lvar:=Var.
Lemma exponent (v:hs_valuation M) : reads v hcs_exponent_template <->
 RelativeCardReadAtoms.unary_result B M 1 (v 0)(v 1).
Proof.
 unfold hcs_exponent_template,RelativeCardReadAtoms.unary_result.
 rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros[z row];exists z;
 now rewrite RelativeHLogic.conjunction,RelativeCardTerms.power_read,RelativeCardZero.equiv_read in *.
Qed.
Lemma addition (v:hs_valuation M):reads v hcs_addition_template <->
 RelativeCardReadAtoms.binary_result B M (v 3)(v 4) 0 (v 0)(v 1)(v 2).
Proof.
 unfold hcs_addition_template,RelativeCardReadAtoms.binary_result.
 rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros[z row];exists z;
 now rewrite RelativeHLogic.conjunction,RelativeCardTables.coproduct_read,RelativeCardZero.equiv_read in *.
Qed.
Lemma multiplication (v:hs_valuation M):reads v hcs_multiplication_template <->
 RelativeCardReadAtoms.binary_result B M (v 3)(v 4) 1 (v 0)(v 1)(v 2).
Proof.
 unfold hcs_multiplication_template,RelativeCardReadAtoms.binary_result.
 rewrite RelativeHLogic.existential;apply RelativeR.congr;split;intros[z row];exists z;
 now rewrite RelativeHLogic.conjunction,RelativeCardTables.product_read,RelativeCardZero.equiv_read in *.
Qed.
Definition environment a b c l r : hs_valuation M :=
 ext a (ext b (ext c (ext l (ext r (fun _=>r))))).
Variable packet:GraphCertificate.certificate.
Lemma compare a b c l r (na:N a)(nb:N b)(nc:N c)(nl:N l)(nr:N r)(apart:E l r->B):
 let v:=environment a b c l r in
 (reads v h_full_nat_exp_template <-> RelativeCardReadAtoms.unary_result B M 1 a b) /\
 (reads v h_full_nat_add_template <-> RelativeCardReadAtoms.binary_result B M l r 0 a b c) /\
 (reads v h_full_nat_mul_template <-> RelativeCardReadAtoms.binary_result B M l r 1 a b c).
Proof.
 cbv zeta;destruct packet as[n pr]. pose(v:=environment a b c l r).
 assert (natural:forall i,i<5->N(v i)) by(intros[|[|[|[|[|i]]]]] lt;try assumption;lia).
 assert (admitted:reads v(hfm_witnesses 5 n)).
 { apply(proj2(ConstructiveMargin.witnesses B M hm 5 n v));intros i hi;apply RelativeCardReadAnchors.on_margin,natural,hi. }
 pose proof(RelativeHLogic.sound B M hm _ pr (fun _=>r) r l c b a admitted apart)as comp.
 change(reads v(And (Iff h_full_nat_exp_template hcs_exponent_template)
  (And (Iff h_full_nat_add_template hcs_addition_template)(Iff h_full_nat_mul_template hcs_multiplication_template))))in comp.
 rewrite !RelativeHLogic.conjunction,!RelativeCardPairs.iff_read,exponent,addition,multiplication in comp.
 exact comp.
Qed.

Theorem graphs l r (nl:N l)(nr:N r)(apart:E l r->B):RelativeCardReadAtoms.graphs B M l r.
Proof.
 constructor;intros v na nb.
 - destruct(compare (v 0)(v 1)(v 0)l r na nb na nl nr apart)as[comparison _].
   refine(iff_trans _ comparison);apply(RelativeHLogic.ext B M _ 2 h_full_nat_exp_template_scoped).
   intros[|[|i]] hi;try reflexivity;lia.
 - intro nc;destruct(compare (v 0)(v 1)(v 2)l r na nb nc nl nr apart)as[_[comparison _]].
   refine(iff_trans _ comparison);apply(RelativeHLogic.ext B M _ 3 h_full_nat_add_template_scoped).
   intros[|[|[|i]]] hi;try reflexivity;lia.
 - intro nc;destruct(compare (v 0)(v 1)(v 2)l r na nb nc nl nr apart)as[_[_ comparison]].
   refine(iff_trans _ comparison);apply(RelativeHLogic.ext B M _ 3 h_full_nat_mul_template_scoped).
   intros[|[|[|i]]] hi;try reflexivity;lia.
Qed.
End Installing.
Theorem uniform (packet:GraphCertificate.certificate):RelativeCardReadSingle.uniform_graphs.
Proof. intros B M hm;apply(RelativeCardReadAnchors.install B M hm);intros;apply(graphs B M hm packet);assumption. Qed.
Print Assumptions uniform.
