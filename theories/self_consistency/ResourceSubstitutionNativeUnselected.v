(** The unselected-variable operational clause. A genuine index-lifting
    witness is used in the inverse position Lift(k,j,i): standard traces
    remove the unselected index i to j. The proof and stream remain literal,
    and the use log is empty. There is no endpoint Analysis/Gen/Valid field. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceSourceLiftIndex.
Import ListNotations.
Module ResourceSubstitutionNativeUnselected.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier.

Definition Nil := NClosed(atom GEmpty).
Definition SourceVariable i := Node(NClosed(atom TVar))i.
Definition ProofVariable A := Node(NClosed(atom CVar))A.
Definition indices := [(0,C);(1,C);(2,C);(3,C);(4,C);(5,C);(6,C);(7,C)].
Definition payloads := [(10,C);(11,C);(12,C);(13,C);(14,C)].
Definition guards := [(20,ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift
  (NVar 10)(NVar 12)(NVar 11));(21,G(NVar 13));(22,G(NVar 14))].
Definition args := payloads++guards.
Definition outputs := [NVar 10;SourceVariable(NVar 11);SourceVariable(NVar 12);
 ProofVariable(NVar 13);NVar 14;ProofVariable(NVar 13);Nil;NVar 14].
Definition predicate := npis indices(NSort 6).
Definition method := npis args(napps(NVar 30)outputs).
Definition fields := [(30,predicate);(31,method)].
Definition frame k m m' d stream out used rest := npis fields
 (napps(NVar 30)[k;m;m';d;stream;out;used;rest]).
Definition family_type := close(npis indices(NSort 12))eq_refl.
Definition family := close(nlams indices(frame(NVar 0)(NVar 1)(NVar 2)
 (NVar 3)(NVar 4)(NVar 5)(NVar 6)(NVar 7)))eq_refl.
Definition Unselected k m m' d stream out used rest :=
 napps(NClosed family)[k;m;m';d;stream;out;used;rest].
Definition constructor_type := close(npis args(napps(NClosed family)outputs))eq_refl.
Definition constructor := close(nlams(args++fields)
 (napps(NVar 31)(map NVar[10;11;12;13;14;20;21;22])))eq_refl.

Theorem family_type_sorted : Typed ε family_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem family_sorted : Typed ε family family_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem constructor_type_sorted : Typed ε constructor_type(𝓤 12).
Proof. RkCheck.certify_with 4096. Qed.
Theorem constructor_typed : Typed ε constructor constructor_type.
Proof. RkCheck.certify_with 4096. Qed.
End ResourceSubstitutionNativeUnselected.
Print Assumptions ResourceSubstitutionNativeUnselected.family_type_sorted.
Print Assumptions ResourceSubstitutionNativeUnselected.family_sorted.
Print Assumptions ResourceSubstitutionNativeUnselected.constructor_type_sorted.
Print Assumptions ResourceSubstitutionNativeUnselected.constructor_typed.
