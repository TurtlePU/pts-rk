(** Exact full rank of the finite three-occurrence native frame. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNative.
Import ListNotations.
Module ResourceAnalysisTripleNativeTypes.
Import CommonCodes Core Structural ResourceAnalysisTripleNative.ResourceAnalysisTripleNative.
Definition open_type output : Term nat 4 := match assemble(type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))[90;91;92;93]with Some t=>t|None=>𝓤 0 end.
Definition open_context := ε & ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type & lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace_type & lift_closed ResourceAnalysisLift.ResourceAnalysisLift.graph_type & lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type.
Definition filling : Fin 4->closed_term := fin_match(ResourceAnalysisNative.ResourceAnalysisNative.graph false)(fin_match(ResourceAnalysisLift.ResourceAnalysisLift.graph false)(fin_match ResourceComparisonOperations.ResourceComparisonOperations.trace(fin_match ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal(fun i:Fin 0=>match i with end)))).
Lemma filling_typed : TypedSub open_context ε filling.
Proof.
 intro i;dependent elimination i as[fzero|fsucc i].
 - change(Typed ε(ResourceAnalysisNative.ResourceAnalysisNative.graph false)(replace filling(lift_closed ResourceAnalysisNative.ResourceAnalysisNative.graph_type))).
   rewrite replace_lift_closed,lift_closed_zero;apply ResourceAnalysisNative.ResourceAnalysisNative.graph_sorted.
 - dependent elimination i as[fzero|fsucc i].
   + change(Typed ε(ResourceAnalysisLift.ResourceAnalysisLift.graph false)(replace filling(lift_closed ResourceAnalysisLift.ResourceAnalysisLift.graph_type))).
     rewrite replace_lift_closed,lift_closed_zero;apply ResourceAnalysisLift.ResourceAnalysisLift.graph_sorted.
   + dependent elimination i as[fzero|fsucc i].
     * change(Typed ε ResourceComparisonOperations.ResourceComparisonOperations.trace(replace filling(lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace_type))).
       rewrite replace_lift_closed,lift_closed_zero;apply ResourceComparisonOperations.ResourceComparisonOperations.trace_sorted.
     * dependent elimination i as[fzero|fsucc i];[|dependent elimination i].
       change(Typed ε ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal(replace filling(lift_closed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_type))).
       rewrite replace_lift_closed,lift_closed_zero;apply ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal_sorted.
Qed.
Lemma open_type_sorted output : Typed open_context(open_type output)(𝓤 15).
Proof. destruct output;time RkCheck.certify_with 4096. Qed.
Definition filled_environment := NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.update(NamedTemplates.NamedTemplates.names [])
 93(lift_closed ResourceComparisonDiagonal.ResourceComparisonDiagonal.diagonal))92(lift_closed ResourceComparisonOperations.ResourceComparisonOperations.trace))91(lift_closed(ResourceAnalysisLift.ResourceAnalysisLift.graph false)))90(lift_closed(ResourceAnalysisNative.ResourceAnalysisNative.graph false)).
Lemma filling_environment x : filled_environment x=option_map(replace filling)(NamedTemplates.NamedTemplates.names[90;91;92;93]x).
Proof.
 unfold filled_environment,NamedTemplates.NamedTemplates.update,NamedTemplates.NamedTemplates.names;cbn[lookup];rewrite !lift_closed_zero.
 destruct(Nat.eqb x 90),(Nat.eqb x 91),(Nat.eqb x 92),(Nat.eqb x 93);reflexivity.
Qed.
Lemma type_filling output : replace filling(open_type output)=graph_type output.
Proof.
 assert(E:NamedTemplates.NamedTemplates.evaluate(type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))filled_environment=Some(replace filling(open_type output))).
 { rewrite(NamedTemplates.NamedTemplates.evaluate_replace _ _ _ filling(NamedTemplates.NamedTemplates.names[90;91;92;93])filled_environment filling_environment).
   destruct output;reflexivity. }
 assert(F:NamedTemplates.NamedTemplates.evaluate(type_template output(NVar 90)(NVar 91)(NVar 92)(NVar 93))filled_environment=Some(graph_type output)).
 { unfold filled_environment;rewrite <-!NamedTemplates.NamedTemplates.evaluate_substitute_named;destruct output;apply NamedTemplates.NamedTemplates.close_evaluate. }
 exact(f_equal(fun t=>match t with Some t=>t|None=>𝓤 0 end)(eq_trans(eq_sym E)F)).
Qed.
Theorem graph_type_sorted output : Typed ε(graph_type output)(𝓤 15).
Proof.
 pose proof(typing_replace _ _ _(open_type_sorted output)_ ε filling filling_typed)as H.
 now rewrite type_filling in H.
Qed.
End ResourceAnalysisTripleNativeTypes.
Print Assumptions ResourceAnalysisTripleNativeTypes.graph_type_sorted.
