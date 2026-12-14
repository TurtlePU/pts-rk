(** Actual standard context-operation witnesses for the native triple
    assembler. The shifted context laws do not follow merely from AnalysisLift;
    the terms below construct the separate Bound and Outer certificates. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceAnalysisShift ResourceContextOperationRealization.
Import ListNotations.
Module ResourceTripleContext.
Import CommonCodes Core Structural.
Definition quote_context G := BranchingCarrier.BranchingCarrier.quote(ResourceContextOperations.ResourceContextOperations.encode_context G).
Definition up_context := ResourceAnalysisShift.ResourceAnalysisShift.shift_context 0.
Definition bound_up G := ResourceContextOperationRealization.ResourceContextOperationRealization.bound_witness(up_context G).
Definition outer_up G := ResourceContextOperationRealization.ResourceContextOperationRealization.outer_witness(up_context G).
Theorem bound_up_typed G : Typed ε(bound_up G)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.BoundTerm(quote_context(up_context G))(BranchingCarrier.BranchingCarrier.atom GEmpty)).
Proof.
 unfold bound_up,quote_context,up_context.
 pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.bound_witness_typed(ResourceAnalysisShift.ResourceAnalysisShift.shift_context 0 G))as H.
 rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_bound in H;exact H.
Qed.
Theorem outer_up_typed G : Typed ε(outer_up G)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.OuterTerm(quote_context(up_context G))(quote_context G)).
Proof.
 unfold outer_up,quote_context,up_context.
 pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.outer_witness_typed(ResourceAnalysisShift.ResourceAnalysisShift.shift_context 0 G))as H.
 rewrite ResourceAnalysisShift.ResourceAnalysisShift.shift_context_zero_outer in H;exact H.
Qed.
Definition append23 G2 G3 := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G2 G3.
Definition append1_23 G1 G2 G3 := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G1(G2++G3).
Definition append12 G1 G2 := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G1 G2.
Definition append12_3 G1 G2 G3 := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness(G1++G2)G3.
Theorem append23_typed G2 G3 : Typed ε(append23 G2 G3)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(quote_context G2)(quote_context G3)(quote_context(G2++G3))).
Proof. apply ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed. Qed.
Theorem append1_23_typed G1 G2 G3 : Typed ε(append1_23 G1 G2 G3)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(quote_context G1)(quote_context(G2++G3))(quote_context(G1++(G2++G3)))).
Proof. apply ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed. Qed.
Theorem append12_typed G1 G2 : Typed ε(append12 G1 G2)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(quote_context G1)(quote_context G2)(quote_context(G1++G2))).
Proof. apply ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed. Qed.
Theorem append12_3_typed G1 G2 G3 : Typed ε(append12_3 G1 G2 G3)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(quote_context(G1++G2))(quote_context G3)(quote_context(G1++(G2++G3)))).
Proof.
 unfold append12_3,quote_context;rewrite app_assoc;apply ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed.
Qed.
(** The finite spine also uses literal nil/head append instances. Their
    standard witnesses preserve order and repeated occurrences. *)
Definition left_unit G := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness [] G.
Definition right_unit G := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness G [].
Definition head_prefix i A G D := ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness((i,A)::G)D.
Theorem left_unit_typed G : Typed ε(left_unit G)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(BranchingCarrier.BranchingCarrier.atom GEmpty)(quote_context G)(quote_context G)).
Proof. apply ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed. Qed.
Theorem right_unit_typed G : Typed ε(right_unit G)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(quote_context G)(BranchingCarrier.BranchingCarrier.atom GEmpty)(quote_context G)).
Proof.
 unfold right_unit;pose proof(ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed G [])as H;rewrite app_nil_r in H;exact H.
Qed.
Theorem head_prefix_typed i A G D : Typed ε(head_prefix i A G D)
 (ResourceContextOperationRealization.ResourceContextOperationRealization.AppendTerm(quote_context((i,A)::G))(quote_context D)(quote_context((i,A)::(G++D)))).
Proof. apply ResourceContextOperationRealization.ResourceContextOperationRealization.append_witness_typed. Qed.
End ResourceTripleContext.
Print Assumptions ResourceTripleContext.bound_up_typed.
Print Assumptions ResourceTripleContext.outer_up_typed.
Print Assumptions ResourceTripleContext.append23_typed.
Print Assumptions ResourceTripleContext.append1_23_typed.
Print Assumptions ResourceTripleContext.append12_typed.
Print Assumptions ResourceTripleContext.append12_3_typed.
Print Assumptions ResourceTripleContext.left_unit_typed.
Print Assumptions ResourceTripleContext.right_unit_typed.
Print Assumptions ResourceTripleContext.head_prefix_typed.
