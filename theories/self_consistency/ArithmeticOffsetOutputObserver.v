(** The fixed offset output supports the same auxiliary typing and normality
    tables when completed to a full model. Its actual reserved readback
    region pays for local constructors at every projected binder depth. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalizedProgram ArithmeticHereditaryFacts
 ArithmeticEnvironmentInvariantProgram ArithmeticHereditaryNormalSetup ArithmeticTypedModelSyntax ArithmeticNormalEnvironmentBounds ArithmeticNormalEnvironmentShiftSyntax
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftEnvelopes
 ArithmeticOffsetReadbackBudget ArithmeticStandardOffsetSyntax ArithmeticFixedStandardReadback ArithmeticProjectedBinderBudget ArithmeticProjectedBinderHeight
 ArithmeticTermTowerBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDomainSyntax.
Module ArithmeticOffsetOutputObserver.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation alloc:=ArithmeticProjectedBinderBudget.allocation.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation sy:=ArithmeticTypedModelSyntax.syntax_limit.
Local Abbreviation no:=ArithmeticTypedModelSyntax.normal_limit.
Local Abbreviation en:=ArithmeticTypedModelSyntax.entry_limit.
Local Abbreviation out F T A:=(HereditaryNormalParameters (out_bound F)(out_aux_bound F) Zero (en Zero)(out_original F)(out_aux F) T A).
Local Opaque iterate.
Definition space G P v (A:derives G (alloc P v)):derives G (And (Le (iterate 942 v)(out_bound P))(Le (iterate 942 v)(out_aux_bound P))).
Proof.
 pose proof (and_left _ _ _ A) as mf;pose proof (and_left _ _ _ (and_right _ _ _ A)) as bs.
 assert (off:derives G (Le (src_bound P)(offset_bound P))).
 { eapply transitive;[exact (ArithmeticTypingOffsetModels.source_input_bound _ _ mf)|];eapply transitive;[apply ArithmeticOffsetShiftEnvelopes.carrier_bound|exact (ArithmeticOffsetSubstitutionSetup.offset_capacity _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ mf))]. }
 assert (B:derives G (Le (ArithmeticProjectedBinderBudget.base v)(ArithmeticOffsetReadbackBudget.reserve (standards P)))).
 { eapply transitive;[exact bs|];eapply transitive;[exact off|];eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (V:derives G (Le (iterate 942 v)(ArithmeticOffsetReadbackBudget.uniform (standards P)))).
 { unfold ArithmeticOffsetReadbackBudget.uniform;rewrite ArithmeticProjectedBinderHeight.readback_cost;exact (monotone 552 _ _ _ B). }
 apply and_intro;eapply transitive;[exact V|exact (ArithmeticTypingOffsetSetup.readback_syntax_capacity _ _ mf)|exact V|exact (ArithmeticTypingOffsetSetup.readback_auxiliary_capacity _ _ mf)].
Qed.
Definition conditions_at G P T A (M:derives G (ready P)) (BR:derives G (Le (sy Zero)(out_bound P))) (BN:derives G (Le (no Zero)(out_aux_bound P)))
 (MW:derives G (ArithmeticHereditaryFacts.model Zero (out_original P)(Succ(out_bound P)) T (Succ Zero)))
 (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup (en Zero)(out_aux P)(Succ(out_aux_bound P)) A (Succ(en Zero)))):
 derives G (conditions (out P T A)).
Proof.
 apply and_intro;[exact (ArithmeticTypingOffsetModels.target_original _ _ M)|apply and_intro;[exact (ArithmeticTypingOffsetSetup.target_auxiliary _ _ M)|apply and_intro;[exact MW|apply and_intro;[exact MA|apply and_intro;[|apply eq_reflexivity]]]]].
 unfold ArithmeticNormalEnvironmentBounds.cover,ArithmeticNormalEnvironmentShiftSyntax.bounds;apply and_intro;[|apply and_intro;[|apply and_intro]].
 - eapply transitive;[|exact BR];unfold sy;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[|exact BR];unfold sy;eapply transitive;apply ArithmeticDigitBounds.extend_left.
 - eapply transitive;[|exact BN];unfold no;apply ArithmeticDigitBounds.extend_left.
 - unfold en;apply ArithmeticDigitBounds.extend_left.
Qed.
Definition constant G v t (ht:height t<=942) (closed:subst_term (fun _=>Zero) t=t):derives G (Le t (iterate 942 v)).
Proof. pose proof (expression_bound t G (fun _=>Zero) v (fun _=>zero _ _)) as h;rewrite closed in h;eapply transitive;[exact h|apply height_monotone;exact ht]. Qed.
Theorem observe G P v X (A:derives G (alloc P v))
 (go:forall J f T B,ext G J f->derives J (conditions (out (ren f P) T B))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (space _ _ _ A) as bb;pose proof (and_left _ _ _ A) as mf.
 assert (BR:derives G (Le (sy Zero)(out_bound P))) by (eapply transitive;[apply constant;[vm_compute;lia|reflexivity]|eapply and_left;exact bb]).
 assert (BN:derives G (Le (no Zero)(out_aux_bound P))) by (eapply transitive;[apply constant;[vm_compute;lia|reflexivity]|eapply and_right;exact bb]).
 eapply ex_elim;[exact (ArithmeticHereditaryFacts.exists_model G Zero (out_original P)(Succ(out_bound P))(Succ Zero))|].
 match goal with |-derives (?V::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G V);pose proof (and_right _ _ _ (here K V)) as mw end.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model _ Lookup (en Zero)(out_aux (ren Datatypes.S P))(Succ(out_aux_bound (ren Datatypes.S P)))(Succ(en Zero)))|].
 match type of mw with derives ?J _=>match goal with |-derives (?V::?K) _=>pose (h:=ArithmeticSourceModelWitnesses.under_binder J V);pose proof (and_right _ _ _ (here K V)) as ma end end.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (f:=fun i=>Datatypes.S(Datatypes.S i)).
 assert (mv:ext G _ f) by (intros Y hy;unfold f;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (h _ (m _ hy))).
 eapply (go _ f (Var 1)(Var 0) mv);apply conditions_at.
 - pose proof (mv _ mf) as b;rewrite ArithmeticTypingOffsetSetup.conditions_rename in b;exact b.
 - exact (mv _ BR).
 - exact (mv _ BN).
 - pose proof (h _ mw) as b;rewrite ArithmeticHereditaryFacts.model_rename in b;cbn [rename_term] in b;unfold f;unfold shift_term in b;rewrite ?ArithmeticEquality.rename_term_comp in b;exact b.
 - unfold f;change (out_aux (ren (fun i=>Datatypes.S (Datatypes.S i)) P)) with (rn (fun i=>Datatypes.S (Datatypes.S i)) (out_aux P)).
   change (out_aux_bound (ren (fun i=>Datatypes.S (Datatypes.S i)) P)) with (rn (fun i=>Datatypes.S (Datatypes.S i)) (out_aux_bound P)).
   rewrite <-(ArithmeticEquality.rename_term_comp (out_aux P) Datatypes.S Datatypes.S),<-(ArithmeticEquality.rename_term_comp (out_aux_bound P) Datatypes.S Datatypes.S);exact ma.
Qed.
End ArithmeticOffsetOutputObserver.
Print Assumptions ArithmeticOffsetOutputObserver.space.
Print Assumptions ArithmeticOffsetOutputObserver.observe.
