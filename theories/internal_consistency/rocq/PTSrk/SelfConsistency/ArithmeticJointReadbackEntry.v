(** Initial application and replacement invariants are constructed from
    actual readbacks and operations. Counts, support and input scopes are
    conclusions, using opaque masses only at this initial boundary. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes
 ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticAdditionCancellation ArithmeticBinaryConstructors ArithmeticPairEnvelope
 ArithmeticCallEnvelope ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticWorkerWorkProgram ArithmeticEnvironmentReadbackProgram
 ArithmeticReadbackSupportInitial ArithmeticReadbackFunctionSyntax
 ArithmeticScopeConstructors ArithmeticReadbackMassCarrier ArithmeticReadbackMassBudget
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData ArithmeticJointReadbackResources
 ArithmeticJointReadbackUpdates ArithmeticJointReadbackInitialData ArithmeticJointReadback.
Module ArithmeticJointReadbackEntry.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticJointReadbackSetup.ArithmeticJointReadbackSetup
 ArithmeticJointReadbackData.ArithmeticJointReadbackData
 ArithmeticJointReadbackResources.ArithmeticJointReadbackResources.

Definition code G P l w s a e n k t (HC:derives G (common P l w s a e n k))
 (HE:derives G (ArithmeticPairEnvelope.envelope e t)) :
 derives G (Le t (Exp (code_log P))).
Proof.
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
 exact (ArithmeticCallEnvelope.enlarge G e (code_log P) t
 (current_code G P l w s a e n k HC) HE).
Defined.
Definition apply_invariant G P r n f c F u d U v w l a e
 (HM:derives G (conditions P)) (HC:derives G (common P l w (Succ c) a e n n))
 (RF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;f;c;F]))
 (RU:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;u;d;U]))
 (HD:derives G (Le (Succ d) (Exp l)))
 (HS:derives G (source P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v]))
 (HW:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] w))
 (HB:derives G (Le (binary TApp f u) (Exp a)))
 (HE:derives G (ArithmeticPairEnvelope.envelope e (binary TApp f u))) :
 derives G (application P r n f c F u d U v w l (Succ c) (Succ d) a e).
Proof.
 pose proof (target_context_bound G P l w (Succ c) a e n n HC) as BN.
 pose proof (code G P l w (Succ c) a e n n _ HC HE) as BC.
 assert (BF:derives G (Le f (Exp (code_log P)))) by
 (eapply transitive;[apply forget_successor,first_bound|exact BC]).
 assert (BU:derives G (Le u (Exp (code_log P)))) by
 (eapply transitive;[apply forget_successor,second_bound|exact BC]).
 assert (SA:derives G (scope P n (binary TApp f u))).
 { eapply (ArithmeticScopeConstructors.node G AppNode);
   [exact (original_model G P HM)|
   exact (ArithmeticJointReadbackInitialData.input_scope G P true n f c F HM RF BN BF)|
   exact (ArithmeticJointReadbackInitialData.input_scope G P true n u d U HM RU BN BU)|
   exact (ArithmeticJointReadbackUpdates.scope_head G P n _ HM BN BC)]. }
 unfold application;apply and_intro;[exact HC|].
 apply and_intro.
 - eapply ArithmeticJointReadbackInitialData.opaque;[exact HM| |exact RF].
   eapply transitive;[exact (common_mass_ceiling G P l w (Succ c) a e n n HC)|exact (input_mass G P l w (Succ c) a e n n HC)].
 - apply and_intro.
   + eapply ArithmeticJointReadbackInitialData.opaque;[exact HM| |exact RU].
     eapply transitive;[exact HD|exact (input_mass G P l w (Succ c) a e n n HC)].
   + apply and_intro;[exact HD|].
     apply and_intro;[exact HS|].
     apply and_intro;[exact HW|].
     apply and_intro;[exact SA|].
     apply and_intro;[exact (ArithmeticJointReadbackInitialData.count G P a n _ HM SA HB)|].
     apply and_intro;[exact HE|apply eq_reflexivity].
Defined.
Definition apply G P r n f c F u d U v w l a e
 (HM:derives G (conditions P)) (HC:derives G (common P l w (Succ c) a e n n))
 (RF:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;f;c;F]))
 (RU:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadN [n;u;d;U]))
 (HD:derives G (Le (Succ d) (Exp l)))
 (HS:derives G (source P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v]))
 (HW:derives G (worked P ArithmeticWorkerWorkProgram.Apply [r;n;F;U;v] w))
 (HB:derives G (Le (binary TApp f u) (Exp a)))
 (HE:derives G (ArithmeticPairEnvelope.envelope e (binary TApp f u))) :
 derives G (result P n (binary TApp f u) v (ArithmeticReadbackMassBudget.bound l w (Succ c))).
Proof. eapply ArithmeticJointReadback.apply;[exact HM|].
 exact (apply_invariant G P r n f c F u d U v w l a e HM HC RF RU HD HS HW HB HE). Defined.

Definition replace_invariant G P normal Y J r n k E F t c N x v w l a e d
 (HM:derives G (conditions P)) (HC:derives G (common P l w (Succ c) a e n k))
 (MJ:derives G (ArithmeticEnvironmentReadbackProgram.model Y (normal_table P) (Succ (normal_bound P)) J (Succ Y)))
 (HJ:derives G (ArithmeticEnvironmentReadbackProgram.fact J (Succ Y) n E F d))
 (HD:derives G (Le (Succ d) (Exp l)))
 (RR:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) (ArithmeticReadbackFunctionSyntax.op normal) [k;t;c;N]))
 (HS:derives G (source P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v]))
 (HW:derives G (worked P ArithmeticWorkerWorkProgram.Replace [r;n;F;N;v] w))
 (SE:derives G (scoped P n k E)) (SF:derives G (scoped P n k F))
 (RX:derives G (raw P n E t x)) (SX:derives G (scope P n x))
 (BE:derives G (Le E (Exp a))) (BF:derives G (Le F (Exp a)))
 (BT:derives G (Le t (Exp a))) (BX:derives G (Le x (Exp a)))
 (CE:derives G (ArithmeticPairEnvelope.envelope e E))
 (CT:derives G (ArithmeticPairEnvelope.envelope e t))
 (CX:derives G (ArithmeticPairEnvelope.envelope e x)) :
 derives G (replacement P normal r n k E F t c N x v w l (Succ c) a e).
Proof.
 pose proof (current_count G P l w (Succ c) a e n k HC) as HA.
 pose proof (ArithmeticJointReadbackInitialData.input_scope G P normal k t c N HM RR
 (input_context_bound G P l w (Succ c) a e n k HC)
 (code G P l w (Succ c) a e n k t HC CT)) as ST.
 unfold replacement;apply and_intro;[exact HC|].
 apply and_intro.
 - eapply ArithmeticJointReadbackInitialData.opaque;[exact HM| |exact RR].
   eapply transitive;[exact (common_mass_ceiling G P l w (Succ c) a e n k HC)|exact (input_mass G P l w (Succ c) a e n k HC)].
 - apply and_intro;[exact HS|].
   apply and_intro;[exact HW|].
   apply and_intro.
   + exact (ArithmeticReadbackSupportInitial.initialize G _ _ _ _ _ _ _ _ Y J n k E F (Exp l) d
       (mass_model G P HM) (environment_model G P HM) MJ
       (input_mass G P l w (Succ c) a e n k HC) HD HJ).
   + apply and_intro;[exact SE|].
     apply and_intro;[exact SF|].
     apply and_intro;[exact RX|].
     apply and_intro;[exact ST|].
     apply and_intro;[exact SX|].
     apply and_intro;[exact (ArithmeticJointReadbackInitialData.count G P a k t HM ST BT)|].
     apply and_intro;[exact (ArithmeticJointReadbackInitialData.count G P a n x HM SX BX)|].
     apply and_intro;[exact (ArithmeticJointReadbackInitialData.list G P a n k E HM HA SE BE)|].
     apply and_intro;[exact (ArithmeticJointReadbackInitialData.list G P a n k F HM HA SF BF)|].
     apply and_intro;[exact CE|].
     apply and_intro;[exact CT|].
     apply and_intro;[exact CX|apply eq_reflexivity].
Defined.
End ArithmeticJointReadbackEntry.
Print Assumptions ArithmeticJointReadbackEntry.apply.
Print Assumptions ArithmeticJointReadbackEntry.replace_invariant.
