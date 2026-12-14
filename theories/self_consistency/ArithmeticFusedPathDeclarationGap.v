(** Removing the last slot in a block of fresh variables cancels the
    final weakening of a declaration. The intermediate checker is chosen
    from the original offset bound; it occurs only in the equality proof. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticDigitBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels ArithmeticTypingOffsetOrigin
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetShiftBridge ArithmeticOffsetShiftCoherenceSetup
 ArithmeticFusedFutureCrossOffset ArithmeticFusedFutureMixedComposition ArithmeticFusedSymbolicFreshClassifier ArithmeticModelCarrier
 ArithmeticProjectedBinderBudget ArithmeticTermTowerBounds ArithmeticShiftCancellation.
Module ArithmeticFusedPathDeclarationGap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module U:=ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation frame:=ArithmeticTypingOffsetSetup.conditions. Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation sc:=ArithmeticTypingOffsetOrigin.type_scope. Local Abbreviation sub:=O.substitutions.
Local Abbreviation raw F:=(U.raw_source_bound(sub F)). Local Abbreviation src F:=(U.source_bound(sub F)).
Local Abbreviation sh:=ArithmeticTypingOffsetOrigin.shifted.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition shift G F E n d t v T (m:derives G(frame F))(e:derives G(frame E))(room:derives G(Le(raw F)(src E)))
 (fit:derives G(Le(Succ d)(src F)))(scope:derives G(sc F n t))(first:derives G(off F Zero d t v))(last:derives G(off F Zero(Succ d)t T)):
 derives G(sh E d v T).
Proof.
 pose (ms:=ArithmeticTypingOffsetModels.substitution_conditions _ _ m).
 pose (es:=ArithmeticTypingOffsetModels.substitution_conditions _ _ e).
 pose (sr:=ArithmeticOffsetSubstitutionCarrier.source_to_raw _ _ ms).
 pose (start:=transitive _ _ _ _ sr room).
 pose (cross:=transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.offset_to_raw _ _ ms)
 (transitive _ _ _ _ room (ArithmeticOffsetSubstitutionCarrier.source_to_offset _ _ es))).
 pose (firstE:=ArithmeticFusedFutureCrossOffset.extend G F E d t v m e cross first).
 pose (lastE:=ArithmeticFusedFutureCrossOffset.extend G F E (Succ d)t T m e cross last).
 pose (mid:=ArithmeticOffsetSubstitutionCarrier.offset_scope G(sub F)n Zero d t v ms
 (ArithmeticCallBounds.forget_successor _ _ _ fit)(zero _ _) scope first).
 pose (st:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [n;t] start (U.source_model _ _ ms)(U.source_model _ _ es)scope).
 pose (sv:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope [Add n d;v] room (U.raw_source_model _ _ ms)(U.source_model _ _ es)mid).
 pose (sum:=ArithmeticFusedSymbolicFreshClassifier.increment G d).
 assert (limit:derives G(Le(Add d one)(src E))) by (eapply left_equality;[exact sum|exact (transitive _ _ _ _ fit start)]).
 assert (data:derives G(ArithmeticFusedFutureMixedComposition.data(sub E)n Zero d d one t v)).
 { apply and_intro;[exact es|apply and_intro;[exact st|apply and_intro;[apply zero|apply and_intro;[apply zero|apply and_intro;[apply ArithmeticDigitBounds.extend_left|apply and_intro;assumption]]]]]. }
 assert (whole:derives G(off E Zero(Add d one)t T)) by (eapply ArithmeticFactTransport.transport;[|exact lastE];eqs).
 eapply (ArithmeticOffsetShiftBridge.one_shift G (U.coherence(sub E))(src E)(U.source_table(sub E))(Add n d)d v T);
 [exact (U.coherence_conditions _ _ es)|exact (U.source_model _ _ es)|exact (U.offset_capacity _ _ es)|apply ArithmeticDigitBounds.extend_left|exact sv|].
 exact (ArithmeticFusedFutureMixedComposition.recover G(sub E)n Zero d d one t v T data sv whole).
Qed.
Theorem cancel G F n d t v T B R w x (m:derives G(frame F))(model0:derives G(model B R(Succ B)))
 (fit:derives G(Le(Succ d)(src F)))(scope:derives G(sc F n t))(first:derives G(off F Zero d t v))(last:derives G(off F Zero(Succ d)t T))
 (op:derives G(fact R(Succ B)Substitute[d;w;T;x])):derives G(Eq x v).
Proof.
 eapply (ArithmeticProjectedBinderBudget.construct G(raw F));intros J f E move alloc.
 pose proof(move _ m) as mm;rewrite ArithmeticTypingOffsetSetup.conditions_rename in mm.
 pose proof(move _ model0) as mr;rewrite model_rename in mr.
 pose proof(move _ scope) as sc0;rewrite ArithmeticTypingOffsetOrigin.type_scope_rename in sc0.
 pose proof(move _ first) as o1;rewrite ArithmeticTypingOffsetOrigin.offset_rename in o1.
 pose proof(move _ last) as o2;rewrite ArithmeticTypingOffsetOrigin.offset_rename in o2.
 pose proof(move _ op) as sub0;rewrite fact_rename in sub0.
 pose(P:=O.rename_parameters f F). pose(ee:=and_left _ _ _ alloc).
 assert (room:derives J(Le(raw P)(src E))).
 { eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 390)|eapply transitive;[exact (and_left _ _ _ (and_right _ _ _ alloc))|exact (ArithmeticTypingOffsetModels.source_input_bound _ _ ee)]]. }
 pose (edge:=shift J P E(rn f n)(rn f d)(rn f t)(rn f v)(rn f T)mm ee room(move _ fit)sc0 o1 o2).
 eapply ArithmeticShiftCancellation.cross_model;[exact (U.raw_source_model _ _ (ArithmeticTypingOffsetModels.substitution_conditions _ _ ee))|exact mr|exact edge|exact sub0].
Qed.
End ArithmeticFusedPathDeclarationGap.
Print Assumptions ArithmeticFusedPathDeclarationGap.cancel.
