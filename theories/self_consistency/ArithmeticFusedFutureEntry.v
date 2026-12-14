(** The two visible anchors are stored with a bounded witness. The auxiliary
    Typing component is exactly the output table of the given prefix model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetSetup
 ArithmeticOffsetSubstitutionSetup ArithmeticTypedOffsetPrefix ArithmeticFixedOriginInterpretation ArithmeticFusedFutureTyping ArithmeticFactTransport.
Module ArithmeticFusedFutureEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation future:=ArithmeticFusedFutureTyping.all_prefixes.
Local Abbreviation support:=ArithmeticFusedFutureTyping.support.
Local Abbreviation scope:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation shift:=ArithmeticTypingOffsetOrigin.shifted.
Local Abbreviation ready:=ArithmeticTypingOffsetSetup.conditions.
Local Abbreviation prefix:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
(** Only the syntax and normalized projections are used from this view. *)
Definition readout P:=ArithmeticHereditaryNormalSetup.HereditaryNormalParameters (out_bound P) (out_aux_bound P) Zero Zero (out_original P) (out_aux P) Zero Zero.
Definition point P m D d u V t A:=support P (readout P) m D t A d u V.
Definition entry P m D d u V:=exists_block 2 (src_bound P) (point (up_parameters 2 P) (up 2 m) (up 2 D) (up 2 d) (up 2 u) (up 2 V) (Var 1) (Var 0)).
Lemma point_ren P m D d u V t A f:rename_formula f (point P m D d u V t A)=point (rename_parameters f P) (rename_term f m) (rename_term f D)
 (rename_term f d) (rename_term f u) (rename_term f V) (rename_term f t) (rename_term f A).
Proof. unfold point;rewrite ArithmeticFusedFutureTyping.support_ren;reflexivity. Qed.
Lemma point_sub P m D d u V t A f:subst_formula f (point P m D d u V t A)=point (subst_parameters f P) (subst_term f m) (subst_term f D)
 (subst_term f d) (subst_term f u) (subst_term f V) (subst_term f t) (subst_term f A).
Proof. unfold point;rewrite ArithmeticFusedFutureTyping.support_sub;reflexivity. Qed.
Lemma entry_bounded P m D d u V:bounded (entry P m D d u V).
Proof. apply exists_bounded,ArithmeticFusedFutureTyping.support_bounded. Qed.
Lemma entry_ren P m D d u V f:rename_formula f (entry P m D d u V)=entry (rename_parameters f P) (rename_term f m) (rename_term f D) (rename_term f d) (rename_term f u) (rename_term f V).
Proof. unfold entry;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,up_parameters_rename,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma entry_sub P m D d u V f:subst_formula f (entry P m D d u V)=entry (subst_parameters f P) (subst_term f m) (subst_term f D) (subst_term f d) (subst_term f u) (subst_term f V).
Proof. unfold entry;rewrite ArithmeticGroundHornSyntax.block_subst,point_sub,up_parameters_subst,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Definition install G P m D t A (M:derives G (ready P)) (bt:derives G (Le t (src_bound P))) (ba:derives G (Le A (src_bound P)))
 (st:derives G (scope P m t)) (sa:derives G (scope P m A)) (H:derives G (future P (readout P) m D t A)):derives G (entry P m D Zero t A).
Proof. unfold entry;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>A|_=>t end));[intros [|[|i]] Hi;try lia;assumption|].
 rewrite point_sub,parameters_assign,!ArithmeticLocalAssignments.assign_up;cbn [subst_term]. exact (ArithmeticFusedFutureTyping.install G P (readout P) m D t A M st sa H). Defined.
Definition advance G P m D d u V z W (M:derives G (ready P)) (B:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P))))
 (H:derives G (entry P m D d u V)) (S:derives G (shift P Zero u z)) (T:derives G (shift P Zero V W)):derives G (entry P m D (Succ d) z W).
Proof. pose proof (push 2 (src_bound P) G _ M) as PM;unfold raise in PM;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PM.
 pose proof (push 2 (src_bound P) G _ B) as PB;pose proof (push 2 (src_bound P) G _ S) as PS;unfold raise in PS;rewrite ArithmeticTypingOffsetOrigin.shifted_rename in PS.
 pose proof (push 2 (src_bound P) G _ T) as PT;unfold raise in PT;rewrite ArithmeticTypingOffsetOrigin.shifted_rename in PT.
 unfold entry in *;eapply (ArithmeticBoundedBlockMapping.map_block 2 (src_bound P));[|exact H];eapply ArithmeticFusedFutureTyping.advance;
 [apply under;exact PM|apply under;exact PB|apply here|apply under;exact PS|apply under;exact PT]. Defined.
Definition at_prefix G P m D d n E u V (H:derives G (entry P m D d u V)) (B:derives G (Le d (amount P)))
 (N:derives G (Eq n (Add m d))) (S:derives G (prefix P m D d E)) (BE:derives G (Le E (ArithmeticFixedOriginInterpretation.seed P))):
 derives G (typed (readout P) n E u V).
Proof.
 pose proof (push 2 (src_bound P) G _ B) as PB;pose proof (push 2 (src_bound P) G _ BE) as PE.
 pose proof (push 2 (src_bound P) G _ S) as PS;unfold raise in PS;rewrite ArithmeticTypedOffsetPrefix.state_rename in PS.
 pose proof (push 2 (src_bound P) G _ N) as PN.
 eapply (eliminate 2 (src_bound P));[|exact H];unfold raise;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename.
 eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticFusedFutureTyping.use _ (up_parameters 2 P) (readout (up_parameters 2 P)) (up 2 m) (up 2 D) (Var 1) (Var 0) (up 2 d));
 [apply here|apply under;exact PB|apply under;exact PE|apply under;exact PS]].
 split;[apply under,symmetry;exact PN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
End ArithmeticFusedFutureEntry.
Print Assumptions ArithmeticFusedFutureEntry.install.
Print Assumptions ArithmeticFusedFutureEntry.advance.
Print Assumptions ArithmeticFusedFutureEntry.at_prefix.
