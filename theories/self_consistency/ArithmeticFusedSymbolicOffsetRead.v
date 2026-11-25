(** Compare the recorded substitution and normalization of a declaration
    with a later observation of its weakened classifier. The temporary
    shifted raw term and its normalization script are constructed inside
    the fixed offset allocation. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticTypingOffsetSetup ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetCarrier ArithmeticSelectedDeclarationTransport ArithmeticFusedSymbolicOffsetRoot
 ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticSubstitutionFunctionality ArithmeticReadbackFunctionality ArithmeticFusedSymbolicLowerOffset
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionWitnesses ArithmeticOffsetReadback ArithmeticOffsetReadbackBudget ArithmeticModelCarrier ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicOffsetRead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset. Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dst F:=(ArithmeticFusedSymbolicOffsetRoot.target F Zero Zero). Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].
Definition compare_known G F n j k d u t x h a u1 t1 x1 a1 y script z
 (m:derives G(conditions F))(kj:derives G(Le k j))(jn:derives G(Le j n))(fit:derives G(Le d(amount F)))
 (su:derives G(sc F n u))(st:derives G(sc F(Succ n)t))(old:derives G(row (src F)n j u t x h a))
 (wu:derives G(off F k d u u1))(wt:derives G(off F k d t t1))(wx:derives G(off F k d x x1))(wa:derives G(off F k d a a1))
 (actual:derives G(row (dst F)(Add n d)(Add j d)u1 t1 y script z)):derives G(Eq a1 z).
Proof.
 pose (input:=and_right _ _ _ old).
 pose (sx:=scope_input_fact _ _ _ _ m (ArithmeticTypingOffsetCarrier.readback_scope G false F n x h a m input)).
 pose (low:=ArithmeticFusedSymbolicLowerOffset.substitute_transport G (substitutions F)n j k u t x d u1 t1 x1
 (substitution_conditions _ _ m)kj jn su st sx (scope_input_fact _ _ _ _ m (old_scope_fact _ _ _ _ m (and_left _ _ _ old)))
 (transitive _ _ _ _ fit (amount_input_bound _ _ m))wu wt wx).
 pose (mm:=target_original G F m).
 pose (op:=ArithmeticModelCarrier.original_fact G _ _ _ _ Substitute [Add j d;u1;t1;x1](substitution_capacity G F m)
 (ArithmeticOffsetSubstitutionSetup.target_model _ _ (substitution_conditions _ _ m)) mm low).
 pose (raw:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ mm (and_left _ _ _ actual)op).
 assert (rd:derives G(read (dst F)(Add n d)x1 script z)) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ actual)];eqs).
 pose (w:=ArithmeticOffsetReadback.from_readback G (standards F)(src_bound F)(src_original F)(src_aux F)n k d x h a x1 a1
 (out_bound F)(out_original F)(out_aux_bound F)(out_aux F)(standard_conditions _ _ m)(readback_preconditions _ _ m)(source_original _ _ m)
 (source_auxiliary _ _ m)(readback_input_capacity _ _ m)(transitive _ _ _ _ kj jn)(transitive _ _ _ _ fit (amount_capacity _ _ m))
 input wx wa mm (target_auxiliary _ _ m)(readback_syntax_capacity _ _ m)(readback_auxiliary_capacity _ _ m)).
 eapply ex_elim;[exact w|].
 match goal with |-derives (?E::?C) _=>pose (mv:=ArithmeticSourceModelWitnesses.under_binder G E);
 pose (first:=and_right _ _ _ (here C E)) end.
 pose proof (mv _ m) as mf;rewrite conditions_rename in mf. pose proof(mv _ rd) as last;unfold read in last;rewrite ArithmeticNormalizedFacts.fact_rename in last.
 eapply (ArithmeticReadbackFunctionality.readback_unique _ true);[apply (target_original _ _ mf)|apply (target_auxiliary _ _ mf)|exact first|exact last].
Qed.
Definition compare G F n j k d u t x h a u1 t1 a1 y script z
 (m:derives G(conditions F))(kj:derives G(Le k j))(jn:derives G(Le j n))(fit:derives G(Le d(amount F)))
 (su:derives G(sc F n u))(st:derives G(sc F(Succ n)t))(old:derives G(row (src F)n j u t x h a))
 (wu:derives G(off F k d u u1))(wt:derives G(off F k d t t1))(wa:derives G(off F k d a a1))
 (actual:derives G(row (dst F)(Add n d)(Add j d)u1 t1 y script z)):derives G(Eq a1 z).
Proof.
 pose (sx:=scope_input_fact _ _ _ _ m (ArithmeticTypingOffsetCarrier.readback_scope G false F n x h a m (and_right _ _ _ old))).
 eapply ArithmeticFusedSymbolicLowerOffset.choose;[exact (ArithmeticOffsetSubstitutionWitnesses.construct_one G(substitutions F)n k d x (substitution_conditions _ _ m)
 (transitive _ _ _ _ fit (amount_input_bound _ _ m))(transitive _ _ _ _ kj jn)sx)|].
 intros J f x1 mv wx. pose proof(mv _ m) as mf;rewrite conditions_rename in mf.
 pose proof(mv _ old) as source;rewrite ArithmeticCapturedBinderRows.row_ren in source.
 pose proof(mv _ actual) as dest;rewrite ArithmeticCapturedBinderRows.row_ren in dest.
 pose proof(mv _ su) as s0;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in s0.
 pose proof(mv _ st) as s1;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in s1.
 pose proof(mv _ wu) as ou;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ou.
 pose proof(mv _ wt) as ot;rewrite ArithmeticTypingOffsetOrigin.offset_rename in ot.
 pose proof(mv _ wa) as oa;rewrite ArithmeticTypingOffsetOrigin.offset_rename in oa.
 eapply compare_known;[exact mf|exact (mv _ kj)|exact (mv _ jn)|exact (mv _ fit)|exact s0|exact s1|exact source|exact ou|exact ot|exact wx|exact oa|exact dest].
Qed.
End ArithmeticFusedSymbolicOffsetRead.
Print Assumptions ArithmeticFusedSymbolicOffsetRead.compare.
