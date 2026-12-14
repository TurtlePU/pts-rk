(** Actual zero-expansion leaf certificates, then counted head-path
    prepending. Scope comes from the original normal target. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticNumeralDeductions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackConstructors ArithmeticHeadPathProgram ArithmeticHeadReadbackEnvelope ArithmeticNeutralReadbackEnvelope
 ArithmeticReadbackTraceProgram ArithmeticReadbackTraceBounds ArithmeticReadbackTraceConstructors ArithmeticReadbackTraceBudget
 ArithmeticReadbackCostProgram ArithmeticReadbackCostConstructors ArithmeticNeutralTraceOutput
 ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax ArithmeticStandardTraceModels ArithmeticStandardTraceBudget.
Module ArithmeticStandardTraceLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticReadbackTraceBudget.ArithmeticReadbackTraceBudget
 ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup
 ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax ArithmeticStandardTraceModels.ArithmeticStandardTraceModels.
Definition leaf_tag (variable:bool):=if variable then TVar else TSort.
Definition value G P variable i n a (HC:derives G (conditions P)) (HI:derives G (Le i (seed P)))
 (HO:derives G (Le (Succ Zero) (seed P))) (BN:derives G (Le n (seed P)))
 (BT:derives G (Le (unary (leaf_tag variable) a) (seed P)))
 (HS:derives G (fact (target_syntax_table P) (Succ (target_syntax_bound P)) Scope [n;unary (leaf_tag variable) a])) :
 derives G (prepared P i n (unary (leaf_tag variable) a) (Succ Zero) Zero (unary (leaf_tag variable) a)).
Proof.
 assert (ED:derives G (envelope (exponent (seed P) Zero) (atom (leaf_tag variable)))) by apply ArithmeticNeutralReadbackEnvelope.literal.
 assert (EW:derives G (envelope (exponent (seed P) (Succ Zero)) (unary CVar (atom (leaf_tag variable)))))
 by (apply ArithmeticNeutralReadbackEnvelope.unary_step;exact ED).
 assert (BG:derives G (ArithmeticReadbackTraceBounds.bounds (exponent (seed P) i) n (unary (leaf_tag variable) a) (unary (leaf_tag variable) a)))
 by (apply and_intro;[apply input;exact BN|apply and_intro;apply input;exact BT]).
 assert (RA:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.ReadA
 [n;unary (leaf_tag variable) a;atom (leaf_tag variable);unary (leaf_tag variable) a])).
 { eapply ArithmeticReadbackConstructors.leaf;[exact (normal_model G P HC)|exact HS|].
   eapply transitive;[|exact (normal_capacity G P HC)].
   apply call_bound.
   - eapply transitive;[|apply small]. exact (ArithmeticNumeralDeductions.order 6 5 ltac:(lia) G).
   - split;[apply input;exact BN|split;[apply input;exact BT|split;[apply ArithmeticNeutralReadbackEnvelope.literal|split;[apply input;exact BT|exact tt]]]]. }
 assert (TR:derives G (ArithmeticReadbackTraceProgram.fact (trace_bound P) (trace_table P) false (exponent (seed P) i) n
 (unary (leaf_tag variable) a) (atom (leaf_tag variable)) (unary (leaf_tag variable) a))).
 { eapply ArithmeticReadbackTraceConstructors.leaf;
   [exact (trace_model G P HC)|exact RA|apply input;exact BN|apply input;exact BT|].
   exact (trace_head G (seed P) false i Zero (trace_bound P) n (unary (leaf_tag variable) a) (atom (leaf_tag variable))
    (unary (leaf_tag variable) a) HI (zero G _) (trace_capacity G P HC) BG ED). }
 assert (CR:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) false (atom (leaf_tag variable)) Zero)).
 { eapply ArithmeticReadbackCostConstructors.leaf;[exact (cost_model G P HC)|].
   exact (cost_head G (seed P) false (cost_bound P) (atom (leaf_tag variable)) Zero (cost_capacity G P HC)
    (certificate_bound G (seed P) Zero _ (zero G _) ED) (zero G _)). }
 eapply ArithmeticNeutralTraceOutput.introduce;[exact EW| |].
 - eapply ArithmeticReadbackTraceConstructors.atomic;[exact (trace_model G P HC)|exact TR|].
   exact (trace_head G (seed P) true i (Succ Zero) (trace_bound P) n (unary (leaf_tag variable) a) (unary CVar (atom (leaf_tag variable)))
    (unary (leaf_tag variable) a) HI HO (trace_capacity G P HC) BG EW).
 - eapply ArithmeticReadbackCostConstructors.atomic;[exact (cost_model G P HC)|exact CR|].
   exact (cost_head G (seed P) true (cost_bound P) (unary CVar (atom (leaf_tag variable))) Zero (cost_capacity G P HC)
    (certificate_bound G (seed P) (Succ Zero) _ HO EW) (zero G _)).
Defined.
Definition code_positive G tag a : derives G (Le (Succ Zero) (unary tag a)).
Proof. eapply transitive;[apply successor_monotone,zero|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition room G j tag a : derives G (Le (Add j (Succ Zero)) (ArithmeticStandardTraceBudget.budget j (unary tag a))).
Proof.
 eapply left_equality;[apply symmetry;apply arithmetic,addition_successor|].
 eapply left_equality;[apply symmetry,successor;apply arithmetic,addition_zero|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone,code_positive].
Defined.
Definition leaf G P variable n t j a (HC:derives G (conditions P))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t j (unary (leaf_tag variable) a)))
 (HN:derives G (normal P n (unary (leaf_tag variable) a)))
 (HB:derives G (Le (ArithmeticStandardTraceBudget.budget j (unary (leaf_tag variable) a)) (seed P))) :
 derives G (output P n t j (unary (leaf_tag variable) a)).
Proof.
 assert (BN:derives G (Le n (seed P))) by (eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;j;unary (leaf_tag variable) a] 0 HP)|exact (path_size G P HC)]).
 assert (BT:derives G (Le (unary (leaf_tag variable) a) (seed P))) by (eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;j;unary (leaf_tag variable) a] 3 HP)|exact (path_size G P HC)]).
 assert (BJ:derives G (Le j (seed P))) by (eapply transitive;[apply reflects;exact (field_bound G (path_table P) (Succ (path_bound P)) Context [n;t;j;unary (leaf_tag variable) a] 2 HP)|exact (path_size G P HC)]).
 eapply ArithmeticNeutralTraceOutput.count_equal;[apply arithmetic,addition_zero|].
 eapply ArithmeticNeutralTraceOutput.budget_enlarge;[apply room|].
 eapply prepend;[exact HC|exact BT|exact HP|eapply transitive;[apply room|exact HB]| |].
 - eapply left_equality;[apply symmetry;apply arithmetic,addition_zero|exact BJ].
 - eapply value;[exact HC|exact BT|eapply transitive;[apply code_positive|exact BT]|exact BN|exact BT|exact (target_scope G P n _ HC HN)].
Defined.
End ArithmeticStandardTraceLeaves.
Print Assumptions ArithmeticStandardTraceLeaves.leaf.
