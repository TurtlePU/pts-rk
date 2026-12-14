(** Completeness for the H reading with answer-relative atomic predicates.
    The classically valid formulas used here have object-language proofs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Hw Require Import Theories Hilbert HSetoidSemantics FOLBridgeSyntax HilbertCompleteness
 HModelCompleteness HilbertContext.
From FOL.Completeness Require Import TarskiCompleteness.
From Pi1Limits Require RelativeR RelativeRecovery.
Unset Implicit Arguments.
#[local] Existing Instance h_fol_functions.
#[local] Existing Instance h_fol_predicates.
#[local] Existing Instance Core.FragmentSyntax.frag_operators.

Lemma bounded_bot {ff} n (p:@Core.form _ _ Core.FragmentSyntax.frag_operators ff):
 Bounded.bounded n p -> Bounded.bounded n(SyntacticOps.falsity_to_pred p).
Proof.
 intros old;induction old;cbn;constructor;auto.
 intros t absurd;inversion absurd.
Qed.
Section Target.
Variable D:Type.
Variable I:FragmentCore.interp D.
Variable B:Prop.
Local Abbreviation sat:=(fun rho (a:h_fol_formula)=>@FragmentFacts.sat_bot _ _ D I _ B rho a).
Lemma capture n (p:h_fol_formula) rho tau :
 sat rho(Bounded.capture (ops:=Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All n p)->sat(h_fol_prefix n tau rho)p.
Proof. revert rho;induction n;intros rho H;[exact H|apply IHn,H]. Qed.
Lemma close (p:h_fol_formula) rho tau:sat rho(Bounded.close (ops:=Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.All p) -> sat tau p.
Proof.
 unfold Bounded.close;destruct(Bounded.find_bounded p)as [n fits].
 intros h;pose proof(capture n p rho tau h)as seen.
 eapply FragmentFacts.bound_ext;[apply bounded_bot,fits| |exact seen].
 intros k hk;symmetry;apply h_fol_prefix_lt,hk.
Qed.
Variable root:nat->D.
Variable exploding:FragmentFacts.exploding I B.
Variable accepted:forall q,h_closed_proof_theory q -> sat root q.
Definition arr (p q:h_fol_formula):h_fol_formula:=Core.bin (ops:=Core.FragmentSyntax.frag_operators) Core.FragmentSyntax.Impl p q.
Definition bot:h_fol_formula:=Core.falsity.

Lemma stable p v:RelativeR.J B(sat v p) -> sat v p.
Proof.
 pose(a:=arr (arr (arr p bot) bot) p).
 assert(pr:@FragmentND.prv h_fol_functions h_fol_predicates Core.falsity_on Core.class nil a).
 { unfold a,arr,bot. apply FragmentND.II.
   eapply FragmentND.IE;[apply FragmentND.Pc with(psi:=Core.falsity)|].
   apply FragmentND.II,FragmentND.Exp. eapply FragmentND.IE;
   [apply FragmentND.Ctx;right;left;reflexivity|apply FragmentND.Ctx;left;reflexivity]. }
 apply(close a root v),accepted;split;[apply Bounded.close_closed|].
 apply h_decode_close_provable,h_context_empty_provable. exact(h_fragment_context_compile pr).
Qed.

Lemma term_value d v t :term_wf TH t=true ->
 @FragmentCore.eval h_fol_functions _ D (@FragmentFacts.interp_bot _ _ D B I) v (h_encode_term t)
 = hs_term_denote (hs_of_fol I d) v t.
Proof. induction t;cbn;intro ok;try discriminate;[reflexivity|].
 destruct n;cbn in ok;try discriminate;now rewrite IHt. Qed.
Lemma agreement d p:formula_wf TH p=true -> forall v,
 sat v(h_encode p) <-> RelativeRecovery.interpret B (hs_of_fol I d) v p.
Proof.
 induction p as [a c|f a|f a c|f a c e|p ih q jh|p ih|p ih];intros wf v;
 cbn [formula_wf] in wf;try discriminate.
 - apply andb_true_iff in wf as [wa wc].
   assert(eq:sat v(h_encode(HSyntax.Eq a c)) <->
       hs_formula_denote (hs_of_fol I d)v(HSyntax.Eq a c)).
   { cbn;now rewrite (term_value d v a wa),(term_value d v c wc). }
   change(sat v(h_encode(HSyntax.Eq a c)) <-> RelativeR.J B(hs_formula_denote(hs_of_fol I d)v(HSyntax.Eq a c))).
   split;[intro h;apply RelativeR.unit,eq,h|]. intros h;apply stable;intro denied;apply h;intro hit;apply denied,eq,hit.
 - destruct f;try discriminate. apply andb_true_iff in wf as [wa wc].
   assert(eq:sat v(h_encode(HSyntax.Rel2 0 a c)) <->
       hs_formula_denote (hs_of_fol I d)v(HSyntax.Rel2 0 a c)).
   { cbn;now rewrite (term_value d v a wa),(term_value d v c wc). }
   change(sat v(h_encode(HSyntax.Rel2 0 a c)) <-> RelativeR.J B(hs_formula_denote(hs_of_fol I d)v(HSyntax.Rel2 0 a c))).
   split;[intro h;apply RelativeR.unit,eq,h|]. intros h;apply stable;intro denied;apply h;intro hit;apply denied,eq,hit.
 - apply andb_true_iff in wf as [wp wq]. cbn;rewrite <-(ih wp),<-(jh wq);reflexivity.
 - cbn;rewrite <-(ih wf);reflexivity.
 - cbn;apply FirstOrderModel.all_ext;intro x;apply ih,wf.
Qed.
Lemma laws d:RelativeRecovery.laws B(hs_of_fol I d).
Proof.
 intros label p ax tau;apply(proj1(agreement d p(@accepted_axiom_language TH _ _ ax)tau)).
 eapply close;apply accepted. exact(h_closed_proof_theory_axiom ax).
Qed.
End Target.

Theorem completeness p (wf:formula_wf TH p=true)(closed_p:HSyntax.closed p=true)
 (valid:forall B M, RelativeRecovery.laws B M ->forall v,RelativeRecovery.interpret B M v p):
 Provable TH p.
Proof.
 assert(compiled:Provable TH(h_decode(h_encode p))).
 { eapply h_fragment_theory_compile with(T:=h_closed_proof_theory);[intros q h;exact h|].
   eapply (@semi_completeness_exploding h_fol_functions h_fol_predicates h_fol_function_dec h_fol_predicate_dec
      EnumerabilityFacts.unit_enum EnumerabilityFacts.enumerator__T_unit
      EnumerabilityFacts.bool_enum EnumerabilityFacts.enumerator__T_bool h_closed_proof_theory(h_encode p)).
   - intros q h;exact(proj1 h).
   - now apply h_encode_closed.
   - intros D I B rho explode theory.
     apply(proj2(agreement D I B rho theory (rho 0) p wf rho)).
     apply valid. apply(laws D I B rho theory). }
 exact(D_MP(proj2(h_decode_encode_equivalent wf))compiled).
Qed.
Print Assumptions completeness.
