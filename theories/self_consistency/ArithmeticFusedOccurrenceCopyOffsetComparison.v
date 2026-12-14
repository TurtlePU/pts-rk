(** An observed offset can be compared in EA with an independently sized
    checker. The common larger checker is constructed from the two actual
    bounds and the scope of the shared input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity
 ArithmeticOffsetShiftProgram ArithmeticOffsetShiftTotality ArithmeticOffsetShiftEnvelopes ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier
 ArithmeticOffsetScopedFunctionality ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations
 ArithmeticSelectedStampPrefixSupply ArithmeticSourceModelWitnesses ArithmeticFactTransport.
Module ArithmeticFusedOccurrenceCopyOffsetComparison.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation raw:=ArithmeticCheckerFacts.fact. Local Abbreviation orig:=ArithmeticCheckerFacts.model.
Local Abbreviation om:=ArithmeticOffsetShiftProgram.model. Local Abbreviation off:=ArithmeticOffsetShiftProgram.fact.
Local Abbreviation bound0:=ArithmeticTypingOffsetParameters.src_bound. Local Abbreviation subst0:=ArithmeticTypingOffsetParameters.substitutions.
Local Abbreviation oldbound:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation newbound:=ArithmeticOffsetSubstitutionSetup.offset_bound.
Definition include G W R T V Y U k a t u (WR:derives G(orig W R(Succ W)))(WT:derives G(om W R(Succ W)T(Succ W)))
 (VY:derives G(orig V Y(Succ V)))(VU:derives G(om V Y(Succ V)U(Succ V)))(B:derives G(Le W V))
 (D:derives G(off T(Succ W)k a t u)):derives G(off U(Succ V)k a t u).
Proof.
 pose(s:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ B);pose(o:=ArithmeticModelCarrier.original_included _ _ _ _ _ B WR VY).
 pose(h:=ArithmeticRelativeModelCarrier.included_models G ArithmeticOffsetShiftProgram.program W V _ _ _ _ _ _ B s o WT VU).
 apply and_intro;[eapply transitive;[eapply and_left;exact D|exact s]|eapply ArithmeticPositiveMonotonicity.use_included;[exact h|eapply and_left;exact D|eapply and_right;exact D]].
Defined.
Local Ltac lift_raw m H name:=pose proof(m _ H)as name;rewrite ArithmeticCheckerFacts.model_rename in name.
Local Ltac lift_om m H name:=pose proof(m _ H)as name;rewrite ArithmeticOffsetShiftProgram.model_rename in name.
Local Ltac lift_off m H name:=pose proof(m _ H)as name;rewrite ArithmeticOffsetShiftProgram.fact_rename in name.
Theorem agree G S0 B W R T V Y U n k a t u v
 (SR:derives G(orig S0 B(Succ S0)))(WR:derives G(orig W R(Succ W)))(WT:derives G(om W R(Succ W)T(Succ W)))
 (VY:derives G(orig V Y(Succ V)))(VU:derives G(om V Y(Succ V)U(Succ V)))(depth:derives G(Le k n))
 (scope:derives G(raw B(Succ S0)Scope[n;t]))(L:derives G(off T(Succ W)k a t u))(H:derives G(off U(Succ V)k a t v)):
 derives G(Eq u v).
Proof.
 eapply (ArithmeticSelectedStampPrefixSupply.offset G (Add S0(Add W V)) a);intros K f F mv e amt M.
 pose(P:=subst0 F);pose(M0:=ArithmeticTypingOffsetModels.substitution_conditions K F M).
 pose(cap:=ArithmeticTypingOffsetModels.source_input_bound K F M);pose(c:=ArithmeticOffsetSubstitutionCarrier.source_to_offset K P M0).
 assert (caps:derives K(Le(rn f S0)(oldbound P))) by (eapply transitive;[|exact cap];rewrite e;apply ArithmeticAdditionCancellation.extend_right).
 assert (rhs:derives K(Le(Add(rn f W)(rn f V))(newbound P))) by
 (eapply transitive;[|exact c];eapply transitive;[|exact cap];rewrite e;apply ArithmeticDigitBounds.extend_left).
 lift_raw mv SR ss;lift_raw mv WR wr;lift_om mv WT wt;lift_raw mv VY vy;lift_om mv VU vu;lift_off mv L left0;lift_off mv H right0.
 pose proof(mv _ scope)as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 pose(large:=ArithmeticTypingOffsetOperations.offset_original K F M);pose(large_off:=ArithmeticTypingOffsetOperations.offset_model K F M).
 eapply (ArithmeticOffsetScopedFunctionality.unique K P(rn f n)(rn f k)(rn f a)(rn f t));[exact M0|rewrite <-amt;exact(ArithmeticTypingOffsetModels.amount_input_bound K F M)|exact(mv _ depth)| | |].
 - eapply ArithmeticModelCarrier.original_fact;[exact caps|exact ss|exact(ArithmeticOffsetSubstitutionSetup.source_model K P M0)|exact sc].
 - eapply include;[exact wr|exact wt|exact large|exact large_off|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact rhs]|exact left0].
 - eapply include;[exact vy|exact vu|exact large|exact large_off|eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact rhs]|exact right0].
Qed.
Theorem compact G B S0 W R T V Y U n k a t u
 (SB:derives G(orig B S0(Succ B)))(WR:derives G(orig W R(Succ W)))(WT:derives G(om W R(Succ W)T(Succ W)))
 (VY:derives G(orig V Y(Succ V)))(VU:derives G(om V Y(Succ V)U(Succ V)))
 (cap:derives G(Le(ArithmeticOffsetShiftEnvelopes.limit B)V))(amount:derives G(Le a B))(depth:derives G(Le k n))
 (scope:derives G(raw S0(Succ B)Scope[n;t]))(L:derives G(off T(Succ W)k a t u)):derives G(off U(Succ V)k a t u).
Proof.
 eapply ex_elim;[exact(ArithmeticOffsetShiftTotality.shift_total G B S0 V Y U a n k t SB VY VU cap amount depth scope)|].
 unfold shift_formula;rewrite ArithmeticOffsetShiftProgram.fact_rename.
 match goal with |-derives (?Z::?K) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G Z);pose(z:=and_right _ _ _ (and_right _ _ _ (here K Z)))end.
 lift_raw mv SB sb;lift_raw mv WR wr;lift_om mv WT wt;lift_raw mv VY vy;lift_om mv VU vu;lift_off mv L l.
 pose proof(mv _ scope)as sc;rewrite ArithmeticCheckerFacts.fact_rename in sc.
 eapply ArithmeticFactTransport.transport;[|exact z];do 3(split;[apply eq_reflexivity|]);split;[|exact tt].
 apply symmetry;eapply agree;[exact sb|exact wr|exact wt|exact vy|exact vu|exact(mv _ depth)|exact sc|exact l|exact z].
Qed.
End ArithmeticFusedOccurrenceCopyOffsetComparison.
Print Assumptions ArithmeticFusedOccurrenceCopyOffsetComparison.agree.
Print Assumptions ArithmeticFusedOccurrenceCopyOffsetComparison.compact.
