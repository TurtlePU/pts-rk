(** Output canonicality is derived from the six operational graph rules.
    The induction motive is Unit3 -> Can2(Eval e), of exact rank4.
    Valid(e) itself remains at rank1. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import ResourceAnalysisNative
  BranchingCarrierValidity LowValidityRankPilot NamedInstantiation.
Import ListNotations.
Module ResourceAnalysisValidityTypes.
Import CommonCodes Core Structural.
Module N := ResourceAnalysisNative.ResourceAnalysisNative.
Module E := ResourceExpressionValidity.ResourceExpressionValidity.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Definition inputs_from g := [(0,N.C)]++N.indices++
 [(6,napps g(map NVar[0;1;2;3;4;5]))].
Definition inputs arguments := inputs_from(NClosed(N.graph arguments)).
Definition type_template g := npis(inputs_from g)(V.Can(E.Eval(NVar 5))).
Definition guard_type arguments := close(type_template(NClosed(N.graph arguments)))
 (ltac:(destruct arguments;reflexivity)).
Definition open_type : Term nat 1 := match assemble(type_template(NVar 90))[90]with
 |Some t=>t|None=>𝓤 0 end.
Lemma open_type_sorted : Typed(ε & N.graph_type)open_type(𝓤 13).
Proof. RkCheck.certify_with 1024. Qed.
Theorem guard_type_sorted arguments : Typed ε(guard_type arguments)(𝓤 13).
Proof.
 apply(NamedInstantiation.NamedInstantiation.instantiate_closed(type_template(NVar 90))90
   (N.graph arguments)N.graph_type open_type(𝓤 13)(guard_type arguments)).
 - reflexivity.
 - destruct arguments;apply N.NT.close_evaluate.
 - apply N.graph_sorted.
 - exact open_type_sorted.
Qed.
End ResourceAnalysisValidityTypes.
Print Assumptions ResourceAnalysisValidityTypes.guard_type_sorted.
