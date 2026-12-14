(** The subject and result type of an original product can survive a raw
    substitution whose domain changes grade. Its one replacement value is a
    well-typed sort. Recovering child typing at the source grade therefore
    needs the declaration-to-image typing of the retained environment. *)
From PTSrk Require Import Syntax Context Typing Ranks Preservation Reduction DefEq Inversions.
Module ArithmeticFusedPrepaidRowsMismatch.
Definition small {n}:Term nat n:=Π (𝓤 0) (𝓤 0).
Definition high {n}:Term nat n:=Π small (𝓤 0).
Definition original:Term nat 1:=Π (var fzero) high.
Definition image:Term nat 0:=Π (𝓤 0) high.
Definition source_context:Ctx nat 1:=ε & 𝓤 1.
Lemma high_typed n (C:Ctx nat n):typ C high (𝓤 2).
Proof. eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=0);[eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0);[apply typ_𝓤|apply typ_𝓤|]|apply typ_𝓤|];reflexivity. Qed.
Theorem domain_grade:
 inhabited (wf source_context) /\ typ source_context original (𝓤 2) /\
 original ◁ (𝓤 0)=image /\ typ ε image (𝓤 2) /\ typ ε (𝓤 0) (𝓤 0) /\
 typ source_context (var fzero) (𝓤 1) /\ ~typ ε (𝓤 0) (𝓤 1).
Proof.
 assert (var_typed:typ source_context (var fzero) (𝓤 1)) by exact (@typ_var nat RankSorts 1 source_context fzero).
 split;[constructor;apply wf_cons with (ℓ:=0);[apply wf_empty|apply typ_𝓤;reflexivity]|].
 split;[eapply typ_Π with (ℓₜ:=1) (ℓᵤ:=2);[exact var_typed|apply high_typed|reflexivity]|].
 split;[reflexivity|]. split;[eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=2);[apply typ_𝓤;reflexivity|apply high_typed|reflexivity]|].
 split;[apply typ_𝓤;reflexivity|split;[exact var_typed|]].
 intros bad;apply 𝓤_inversion in bad as [i [ax same]]. change (i=0) in ax;subst i.
 apply equiv_𝓤_inversion in same;discriminate.
Qed.
End ArithmeticFusedPrepaidRowsMismatch.
Print Assumptions ArithmeticFusedPrepaidRowsMismatch.domain_grade.
