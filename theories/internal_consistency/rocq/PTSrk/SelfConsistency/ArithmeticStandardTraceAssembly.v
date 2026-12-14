(** The parent budget absorbs its two child budgets, the literal constructor
    and the complete leading head path, without enlarging any target table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds
 ArithmeticMultiplicationOrder ArithmeticMultiplicationLaws ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHeadPathProgram
 ArithmeticNeutralTraceOutput ArithmeticTraceOutputTransport ArithmeticStandardTraceParameters ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax
 ArithmeticStandardTraceBudget ArithmeticStandardTraceModels ArithmeticStandardTraceViews ArithmeticStandardTraceLeaves ArithmeticStandardTraceJoin.
Module ArithmeticStandardTraceAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticStandardTraceParameters.ArithmeticStandardTraceParameters
 ArithmeticStandardTraceSetup.ArithmeticStandardTraceSetup ArithmeticStandardTraceSyntax.ArithmeticStandardTraceSyntax
 ArithmeticStandardTraceBudget.ArithmeticStandardTraceBudget ArithmeticStandardTraceModels.ArithmeticStandardTraceModels.
Definition count_cover G j u (HU:derives G (Le (Succ Zero) u)) : derives G (Le j (budget j u)).
Proof. eapply transitive;[apply successor_right,reflexive|].
 eapply left_equality;[apply ArithmeticMultiplicationLaws.one_right|apply ArithmeticMultiplicationOrder.right_monotone;exact HU]. Defined.
Definition work_base G q p j : derives G (Le p (ArithmeticStandardTraceJoin.cost_budget q p j)).
Proof. destruct q;apply successor_right;try apply reflexive;apply extend_right. Defined.
Definition parent_room G q h j k x y : derives G
 (Le (Add h (ArithmeticStandardTraceJoin.cost_budget q (budget (Add h (Add j k)) (Add x y)) j))
 (budget (Add h (Add j k)) (binary (tag q) x y))).
Proof. destruct q;[apply binder_room,extend_right|apply binder_room,extend_right|apply head_room,head_first_count]. Defined.
Definition child G P n a j x J I (HC:derives G (conditions P)) (HJ:derives G (Le j J)) (HX:derives G (Le x I))
 (HI:derives G (Le I (seed P))) (HQ:derives G (Le (budget J I) (seed P)))
 (HR:derives G (output P n a j x)) : derives G (prepared P I n a (budget J I) j x).
Proof.
 eapply ArithmeticNeutralTraceOutput.budget_enlarge;[apply monotone;[exact HJ|exact HX]|].
 eapply ArithmeticTraceOutputTransport.reindex;
 [exact (trace_model G P HC)|exact (trace_capacity G P HC)|exact HX|exact HI|
  eapply transitive;[apply monotone;[exact HJ|exact HX]|exact HQ]|exact HR].
Defined.
Definition node G P q n t h a b x y j k (HC:derives G (conditions P))
 (HB:derives G (source P (next q n) b k y))
 (CH:derives G (ArithmeticStandardTraceViews.child_views q P n x y))
 (HP:derives G (ArithmeticHeadPathProgram.fact (path_bound P) (path_table P) n t h (binary (tag q) a b)))
 (HQ:derives G (Le (budget (Add h (Add j k)) (binary (tag q) x y)) (seed P)))
 (HA:derives G (output P n a j x)) (HR:derives G (output P (next q n) b k y)) :
 derives G (output P n t (Add h (Add j k)) (binary (tag q) x y)).
Proof.
 pose (J:=Add h (Add j k));pose (I:=Add x y);pose (Q:=budget J I).
 assert (BU:derives G (Le (binary (tag q) x y) (seed P))) by (eapply transitive;[apply target_cover|exact HQ]).
 assert (BI:derives G (Le (Succ I) (seed P))) by (eapply transitive;[apply binary_sum|exact BU]).
 assert (BW:derives G (Le (Add h (ArithmeticStandardTraceJoin.cost_budget q Q j)) (seed P)))
 by (eapply transitive;[apply parent_room|exact HQ]).
 assert (BQ:derives G (Le Q (seed P))) by
 (eapply transitive;[apply work_base|eapply transitive;[apply extend_left|exact BW]]).
 assert (BJ:derives G (Le J (seed P))) by
 (eapply transitive;[apply count_cover,ArithmeticStandardTraceLeaves.code_positive|exact HQ]).
 assert (HG:derives G (ArithmeticStandardTraceJoin.guards P q I Q n b x j k)).
 { apply and_intro;[exact HC|].
   apply and_intro;[exact BI|].
   apply and_intro;[eapply transitive;[apply extend_left|exact BW]|].
   apply and_intro.
   - eapply transitive;[apply extend_left|exact BJ].
   - apply and_intro;[apply target_cover|apply and_intro].
     + eapply source_scope;[exact HC|exact HB|eapply and_left;eapply and_right;exact CH].
     + eapply and_right;eapply and_right;exact CH. }
 assert (JOIN:derives G (ArithmeticStandardTraceJoin.combined P q I Q n a b x y j k)).
 { eapply ArithmeticStandardTraceJoin.join;[exact HG| |];eapply child;
   [exact HC|apply first_count|apply extend_right|apply forget_successor;exact BI|exact BQ|exact HA|
    exact HC|apply second_count|apply extend_left|apply forget_successor;exact BI|exact BQ|exact HR]. }
 eapply ArithmeticNeutralTraceOutput.budget_enlarge;[apply parent_room|].
 eapply ArithmeticTraceOutputTransport.reindex;
 [exact (trace_model G P HC)|exact (trace_capacity G P HC)|apply binary_sum|exact BU|exact BW|].
 eapply prepend;[exact HC|exact BI|exact HP|exact BW|exact BJ|exact JOIN].
Defined.
End ArithmeticStandardTraceAssembly.
Print Assumptions ArithmeticStandardTraceAssembly.child.
Print Assumptions ArithmeticStandardTraceAssembly.node.
