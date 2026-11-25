(** A fixed neutral application with fixed result type can force an
    arbitrarily large hidden product domain. Even changing the intermediate
    typing by conversion cannot remove the required universe literal. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks Preservation Reduction DefEq Inversions.
From PTSrk.NormalizationComplexity Require Import Rank Literals.
From PTSrk.SelfConsistency Require Import WorkerBodyParallelSiblings.
Module ArithmeticFusedTerminalProductHidden.
Local Abbreviation code:=WorkerBodyParallelSiblings.number.
Definition environment q:Ctx nat 2:=(ε & 𝓤 q) & Π (𝓤 q) (𝓤 0).
Definition head:Term nat 2:=var fzero.
Definition argument:Term nat 2:=var (fsucc fzero).
Definition subject:=app head argument.
Lemma well_formed q:wf (environment q).
Proof.
 apply wf_cons with (ℓ:=1);[apply wf_cons with (ℓ:=0);[apply wf_empty|apply typ_𝓤;reflexivity]|].
 apply typ_Π with (ℓₜ:=0) (ℓᵤ:=0);[apply typ_𝓤|apply typ_𝓤|];reflexivity.
Qed.
Lemma typed q:typ (environment q) subject (𝓤 0).
Proof.
 change (typ (environment q) (app head argument) ((𝓤 0) ◁ argument)).
 eapply (typ_app (𝓤 q));[exact (@typ_var nat RankSorts 2 (environment q) fzero)|
 exact (@typ_var nat RankSorts 2 (environment q) (fsucc fzero))].
Qed.
Lemma required q (A:Term nat 2) (B:Term nat 3)
 (function:typ (environment q) head (Π A B)):q<=code A.
Proof.
 pose proof (var_inversion RankSorts fzero (Π A B) function) as h.
 change (Π A B =ᵝ Π (𝓤 q) (𝓤 0)) in h.
 pose proof (proj1 (equiv_Π_inversion _ _ _ _ h)) as same.
 apply def_equiv_prop in same as [u [left right]].
 assert (u=𝓤 q) as same_u by (inversion right;subst;[reflexivity|match goal with c:step _ _ (𝓤 _) _|-_=>inversion c end]).
 subst u. exact (Nat.le_trans _ _ _ (reachable_sort_literal A q left) (proj2 (WorkerBodyParallelSiblings.fields _ A))).
Qed.
Theorem exceeds (price:nat->nat->nat):exists q,
 inhabited (wf (environment q)) /\ typ (environment q) subject (𝓤 0) /\
 forall (A:Term nat 2) (B:Term nat 3),typ (environment q) head (Π A B)->price (code subject) (code (@𝓤 nat 2 0))<code A.
Proof.
 set (p:=price (code subject) (code (@𝓤 nat 2 0))). exists (S p).
 split;[constructor;apply well_formed|split;[apply typed|]].
 intros A B h;exact (required (S p) A B h).
Qed.
End ArithmeticFusedTerminalProductHidden.
Print Assumptions ArithmeticFusedTerminalProductHidden.exceeds.
