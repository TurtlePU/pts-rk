(** Actual original typing of both finite constructor assemblies. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNativeAssembly.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNativeAssemblyTypes.
Module ResourceAnalysisTripleNativeAssemblyProofs.
Import Core ResourceAnalysisTripleNativeAssembly.ResourceAnalysisTripleNativeAssembly.
Lemma generic_term_typed output : Typed ε(generic_term output)(generic_type output).
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192(generic_term output)ε(generic_type output)16);
 [constructor|apply ResourceAnalysisTripleNativeAssemblyTypes.ResourceAnalysisTripleNativeAssemblyTypes.generic_type_sorted|].
 destruct output;time vm_compute;reflexivity.
Qed.
End ResourceAnalysisTripleNativeAssemblyProofs.
Print Assumptions ResourceAnalysisTripleNativeAssemblyProofs.generic_term_typed.
