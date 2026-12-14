(** The literal neutral atomic-application branch constructs an actual trace
    and its exact summed expansion count in fixed target models. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceEnlargement
 ArithmeticReadbackTraceBudget ArithmeticReadbackCostProgram ArithmeticReadbackCostConstructors ArithmeticNeutralTraceOutput.
Module ArithmeticNeutralTraceAtomic.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget.ArithmeticReadbackTraceBudget
 ArithmeticNeutralTraceOutput.ArithmeticNeutralTraceOutput.
Definition reindex G normal B i q j V W T m H U n t d v
 (MH:derives G (ArithmeticReadbackTraceProgram.model V T m H))
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T m U))
 (HC:derives G (Le (trace_limit B) W)) (HI:derives G (Le i j)) (HJ:derives G (Le j B)) (HQ:derives G (Le q B))
 (HD:derives G (envelope (exponent B q) d)) (HF:derives G (ArithmeticReadbackTraceProgram.fact V H normal (exponent B i) n t d v)) :
 derives G (ArithmeticReadbackTraceProgram.fact W U normal (exponent B j) n t d v).
Proof. eapply ArithmeticReadbackTraceEnlargement.enlarge_trace;
 [exact MH|exact MU|exact (enlargement_room G B j W HJ HC)|exact (certificate_bound G B q d HQ HD)|apply monotone;exact HI|exact HF]. Defined.
Definition application G B i q V W T m H U Z K n f F u v a du j k
 (MH:derives G (ArithmeticReadbackTraceProgram.model V T m H))
 (MU:derives G (ArithmeticReadbackTraceProgram.model W T m U))
 (MK:derives G (ArithmeticReadbackCostProgram.model Z T m K))
 (HI:derives G (Le (Succ i) B)) (HQ:derives G (Le (Succ q) B))
 (HC:derives G (Le (trace_limit B) W)) (HZ:derives G (Le (cost_limit B) Z))
 (HF:derives G (ArithmeticReadbackTraceProgram.fact V H false (exponent B i) n f a F))
 (HU:derives G (ArithmeticReadbackTraceProgram.fact V H true (exponent B i) n u du v))
 (EA:derives G (envelope (exponent B q) a)) (EU:derives G (envelope (exponent B q) du))
 (HJ:derives G (Le (Add j k) B))
 (CF:derives G (ArithmeticReadbackCostProgram.fact Z K false a j))
 (CU:derives G (ArithmeticReadbackCostProgram.fact Z K true du k)) :
 derives G (result B W U Z K (Succ i) n (binary TApp f u) (Succ q) (Add j k) (binary TApp F v)).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G false V T m H (exponent B i) n f a F MH HF) as BF.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true V T m H (exponent B i) n u du v MH HU) as BU.
 assert (BG:derives G (ArithmeticReadbackTraceBounds.bounds (exponent B (Succ i)) n (binary TApp f u) (binary TApp F v))).
 { apply and_intro.
   - eapply enlarge;[apply monotone;apply successor_right,reflexive|eapply and_left;exact BF].
   - apply and_intro;apply ArithmeticNeutralReadbackEnvelope.binary_step.
     + eapply and_left;eapply and_right;exact BF.
     + eapply and_left;eapply and_right;exact BU.
     + eapply and_right;eapply and_right;exact BF.
     + eapply and_right;eapply and_right;exact BU. }
 pose proof (ArithmeticNeutralReadbackEnvelope.binary_step G B q TApp a du EA EU) as EB.
 pose proof (ArithmeticNeutralReadbackEnvelope.atomic_application G B q a du EA EU) as ED.
 assert (RA:derives G (ArithmeticReadbackTraceProgram.fact W U false (exponent B (Succ i)) n (binary TApp f u) (binary TApp a du) (binary TApp F v))).
 { eapply (ArithmeticReadbackTraceConstructors.node _ AppNode);[exact MU| | | | |].
   - eapply reindex;[exact MH|exact MU|exact HC|apply successor_right,reflexive|exact HI|apply forget_successor;exact HQ|exact EA|exact HF].
   - eapply reindex;[exact MH|exact MU|exact HC|apply successor_right,reflexive|exact HI|apply forget_successor;exact HQ|exact EU|exact HU].
   - eapply and_left;eapply and_right;exact BG.
   - eapply and_right;eapply and_right;exact BG.
   - exact (trace_head G B false (Succ i) (Succ q) W n (binary TApp f u) (binary TApp a du) (binary TApp F v) HI HQ HC BG EB). }
 assert (CA:derives G (ArithmeticReadbackCostProgram.fact Z K false (binary TApp a du) (Add j k))).
 { eapply (ArithmeticReadbackCostConstructors.node _ AppNode);[exact MK|exact CF|exact CU|].
   exact (cost_head G B false Z (binary TApp a du) (Add j k) HZ (certificate_bound G B (Succ q) _ HQ EB) HJ). }
 eapply introduce;[exact ED| |].
 - eapply ArithmeticReadbackTraceConstructors.atomic;[exact MU|exact RA|].
   exact (trace_head G B true (Succ i) (Succ q) W n (binary TApp f u) (unary CVar (binary TApp a du)) (binary TApp F v) HI HQ HC BG ED).
 - eapply ArithmeticReadbackCostConstructors.atomic;[exact MK|exact CA|].
   exact (cost_head G B true Z (unary CVar (binary TApp a du)) (Add j k) HZ (certificate_bound G B (Succ q) _ HQ ED) HJ).
Defined.
End ArithmeticNeutralTraceAtomic.
Print Assumptions ArithmeticNeutralTraceAtomic.reindex.
Print Assumptions ArithmeticNeutralTraceAtomic.application.
