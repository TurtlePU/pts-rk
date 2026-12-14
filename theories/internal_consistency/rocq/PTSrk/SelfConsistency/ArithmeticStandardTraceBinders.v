(** Product and annotated-lambda trace construction with one budget step,
    retaining both child traces and the exact sum of their expansion counts. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram
 ArithmeticBinaryConstructors ArithmeticReadbackNodeCases ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceBudget
 ArithmeticReadbackCostProgram ArithmeticReadbackCostConstructors ArithmeticNeutralTraceAtomic ArithmeticNeutralTraceOutput
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.
Module ArithmeticStandardTraceBinders.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget.ArithmeticReadbackTraceBudget
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax.
Definition node (lambda:bool):=if lambda then LamNode else PiNode.
Definition wrapped_binary G B q tag a b (HA:derives G (envelope (exponent B q) a)) (HB:derives G (envelope (exponent B q) b)) :
 derives G (envelope (exponent B (Succ q)) (unary CVar (binary tag a b))).
Proof. eapply enlarge;[apply ArithmeticNeutralReadbackEnvelope.three_layers|].
 apply pair_envelope;[eapply enlarge;[exact (level_increases 2 G (exponent B q))|apply ArithmeticNeutralReadbackEnvelope.literal]|].
 apply pair_envelope;[eapply enlarge;[apply next_increases|apply ArithmeticNeutralReadbackEnvelope.literal]|apply pair_envelope;assumption]. Defined.
Definition value G P lambda i q n a b da db x y j k (HC:derives G (conditions P))
 (HI:derives G (Le (Succ i) (seed P))) (HQ:derives G (Le (Succ q) (seed P)))
 (HJ:derives G (Le (Add j k) (seed P)))
 (HA:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) true (exponent (seed P) i) n a da x))
 (HB:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) true (exponent (seed P) i) (Succ n) b db y))
 (EA:derives G (envelope (exponent (seed P) q) da)) (EB:derives G (envelope (exponent (seed P) q) db))
 (CA:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true da j))
 (CB:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true db k)) :
 derives G (prepared P (Succ i) n (binary (tag (node lambda)) a b) (Succ q) (Add j k) (binary (tag (node lambda)) x y)).
Proof.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true (trace_bound P) (normal_table P) (Succ (normal_bound P)) (trace_table P)
  (exponent (seed P) i) n a da x (trace_model G P HC) HA) as BA.
 pose proof (ArithmeticReadbackTraceBounds.root_bounds G true (trace_bound P) (normal_table P) (Succ (normal_bound P)) (trace_table P)
  (exponent (seed P) i) (Succ n) b db y (trace_model G P HC) HB) as BB.
 assert (BG:derives G (ArithmeticReadbackTraceBounds.bounds (exponent (seed P) (Succ i)) n
  (binary (tag (node lambda)) a b) (binary (tag (node lambda)) x y))).
 { apply and_intro.
   - eapply enlarge;[apply monotone;apply successor_right,reflexive|eapply and_left;exact BA].
   - apply and_intro;apply ArithmeticNeutralReadbackEnvelope.binary_step;
     [eapply and_left;eapply and_right;exact BA|eapply and_left;eapply and_right;exact BB|
      eapply and_right;eapply and_right;exact BA|eapply and_right;eapply and_right;exact BB]. }
 pose proof (ArithmeticNeutralReadbackEnvelope.binary_step G (seed P) q (ArithmeticReadbackNodeCases.certificate_tag (node lambda)) da db EA EB) as ED.
 assert (TR:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) (ArithmeticReadbackNodeCases.normal (node lambda))
  (exponent (seed P) (Succ i)) n (binary (tag (node lambda)) a b)
  (binary (ArithmeticReadbackNodeCases.certificate_tag (node lambda)) da db) (binary (tag (node lambda)) x y))).
 { eapply (ArithmeticReadbackTraceConstructors.node _ (node lambda));[exact (trace_model G P HC)| | | | |].
   - destruct lambda; eapply ArithmeticNeutralTraceAtomic.reindex;
     [exact (trace_model G P HC)|exact (trace_model G P HC)|exact (trace_capacity G P HC)|apply successor_right,reflexive|exact HI|apply forget_successor;exact HQ|exact EA|exact HA|
      exact (trace_model G P HC)|exact (trace_model G P HC)|exact (trace_capacity G P HC)|apply successor_right,reflexive|exact HI|apply forget_successor;exact HQ|exact EA|exact HA].
   - destruct lambda; eapply ArithmeticNeutralTraceAtomic.reindex;
     [exact (trace_model G P HC)|exact (trace_model G P HC)|exact (trace_capacity G P HC)|apply successor_right,reflexive|exact HI|apply forget_successor;exact HQ|exact EB|exact HB|
      exact (trace_model G P HC)|exact (trace_model G P HC)|exact (trace_capacity G P HC)|apply successor_right,reflexive|exact HI|apply forget_successor;exact HQ|exact EB|exact HB].
   - eapply and_left;eapply and_right;exact BG.
   - eapply and_right;eapply and_right;exact BG.
   - exact (trace_head G (seed P) (ArithmeticReadbackNodeCases.normal (node lambda)) (Succ i) (Succ q) (trace_bound P) n
      (binary (tag (node lambda)) a b) (binary (ArithmeticReadbackNodeCases.certificate_tag (node lambda)) da db) (binary (tag (node lambda)) x y)
      HI HQ (trace_capacity G P HC) BG ED). }
 assert (CR:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) (ArithmeticReadbackNodeCases.normal (node lambda))
  (binary (ArithmeticReadbackNodeCases.certificate_tag (node lambda)) da db) (Add j k))).
 { eapply (ArithmeticReadbackCostConstructors.node _ (node lambda));[exact (cost_model G P HC)|destruct lambda;exact CA|exact CB|].
   exact (cost_head G (seed P) (ArithmeticReadbackNodeCases.normal (node lambda)) (cost_bound P)
    (binary (ArithmeticReadbackNodeCases.certificate_tag (node lambda)) da db) (Add j k) (cost_capacity G P HC)
    (certificate_bound G (seed P) (Succ q) _ HQ ED) HJ). }
 destruct lambda.
 - eapply ArithmeticNeutralTraceOutput.introduce;[exact ED|exact TR|exact CR].
 - pose proof (wrapped_binary G (seed P) q TPi da db EA EB) as EW.
   eapply ArithmeticNeutralTraceOutput.introduce;[exact EW| |].
   + eapply ArithmeticReadbackTraceConstructors.atomic;[exact (trace_model G P HC)|exact TR|].
     exact (trace_head G (seed P) true (Succ i) (Succ q) (trace_bound P) n (binary TPi a b) (unary CVar (binary TPi da db)) (binary TPi x y)
       HI HQ (trace_capacity G P HC) BG EW).
   + eapply ArithmeticReadbackCostConstructors.atomic;[exact (cost_model G P HC)|exact CR|].
     exact (cost_head G (seed P) true (cost_bound P) (unary CVar (binary TPi da db)) (Add j k) (cost_capacity G P HC)
       (certificate_bound G (seed P) (Succ q) _ HQ EW) HJ).
Defined.
End ArithmeticStandardTraceBinders.
Print Assumptions ArithmeticStandardTraceBinders.value.
