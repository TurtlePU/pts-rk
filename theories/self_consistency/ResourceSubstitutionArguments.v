(** Actual empty/cons argument-list traversal using selected-variable visits.
    The first visit's literal suffix feeds the tail traversal. Ordered use
    logs are combined by an independent plain-list append certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSubstitutionLists ResourceSubstitutionNativeSelected.
Import ListNotations.
Module ResourceSubstitutionArguments.
Import CommonCodes Core Structural.

Definition C := BranchingCarrier.BranchingCarrier.C.
Definition G := BranchingCarrier.BranchingCarrier.G.
Definition Nil := ResourceSubstitutionLists.ResourceSubstitutionLists.Nil.
Definition Cons := ResourceSubstitutionLists.ResourceSubstitutionLists.Cons.
Definition indices := [(0,C);(1,C);(2,C);(3,C);(4,C);(5,C);(6,C)].
Definition AR k m ds stream outs used rest := napps(NVar 20)[k;m;ds;stream;outs;used;rest].
Definition nil_args := [(30,C);(31,C);(32,C);
  (33,G(NVar 30));(34,G(NVar 31));(35,G(NVar 32))].
Definition nil_outputs := [NVar 30;NVar 31;Nil;NVar 32;Nil;Nil;NVar 32].
Definition cons_codes := [(30,C);(31,C);(32,C);(33,C);(34,C);(35,C);
  (36,C);(37,C);(38,C);(39,C);(40,C);(41,C)].
Definition child := ResourceSubstitutionNativeSelected.ResourceSubstitutionNativeSelected.Selected
  (NVar 30)(NVar 31)(NVar 32)(NVar 34)(NVar 35)(NVar 36)(NVar 37).
Definition logs := ResourceSubstitutionLists.ResourceSubstitutionLists.App
  (NVar 36)(NVar 39)(NVar 41).
Definition cons_outputs := [NVar 30;NVar 31;Cons(NVar 32)(NVar 33);NVar 34;
  Cons(NVar 35)(NVar 38);NVar 41;NVar 40].
Definition cons_method_args := cons_codes++[(50,child);
  (51,AR(NVar 30)(NVar 31)(NVar 33)(NVar 37)(NVar 38)(NVar 39)(NVar 40));
  (52,logs)].
Definition fields := [(20,npis indices(NSort 6));
  (21,npis nil_args(napps(NVar 20)nil_outputs));
  (22,npis cons_method_args(napps(NVar 20)cons_outputs))].
Definition family_type := close(npis indices(NSort 12))eq_refl.
Definition family := close(nlams indices(npis fields
  (AR(NVar 0)(NVar 1)(NVar 2)(NVar 3)(NVar 4)(NVar 5)(NVar 6))))eq_refl.
Definition Arguments k m ds stream outs used rest :=
  napps(NClosed family)[k;m;ds;stream;outs;used;rest].
Definition nil_type := close(npis nil_args(napps(NClosed family)nil_outputs))eq_refl.
Definition nil := close(nlams(nil_args++fields)
  (napps(NVar 21)(map NVar[30;31;32;33;34;35])))eq_refl.
Definition cons_args := cons_codes++[(50,child);
  (51,Arguments(NVar 30)(NVar 31)(NVar 33)(NVar 37)(NVar 38)(NVar 39)(NVar 40));
  (52,logs)].
Definition cons_type := close(npis cons_args(napps(NClosed family)cons_outputs))eq_refl.
Definition cons := close(nlams(cons_args++fields)
  (napps(NVar 22)(map NVar[30;31;32;33;34;35;36;37;38;39;40;41;50]++
    [napps(NVar 51)[NVar 20;NVar 21;NVar 22];NVar 52])))eq_refl.
Theorem family_type_sorted : Typed ε family_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem family_sorted : Typed ε family family_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem nil_type_sorted : Typed ε nil_type(𝓤 12).
Proof. RkCheck.certify_with 4096. Qed.
Theorem nil_typed : Typed ε nil nil_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem cons_type_sorted : Typed ε cons_type(𝓤 13).
Proof. RkCheck.certify_with 4096. Qed.
Theorem cons_typed : Typed ε cons cons_type.
Proof. RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionArguments.
Print Assumptions ResourceSubstitutionArguments.family_sorted.
Print Assumptions ResourceSubstitutionArguments.nil_typed.
Print Assumptions ResourceSubstitutionArguments.cons_typed.
