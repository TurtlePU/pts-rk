(** Generic parameter telescope formation, cached independently of the constructor proof. *)
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From Interpretation_of_R Require Import DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import ResourceAnalysisTripleNativeAssembly.
Module ResourceAnalysisTripleNativeAssemblyTypes.
Import Core ResourceAnalysisTripleNativeAssembly.ResourceAnalysisTripleNativeAssembly.
Lemma generic_type_sorted output : Typed ε(generic_type output)(𝓤 16).
Proof. destruct output;time RkCheck.certify_with 8192. Qed.
End ResourceAnalysisTripleNativeAssemblyTypes.
Print Assumptions ResourceAnalysisTripleNativeAssemblyTypes.generic_type_sorted.
