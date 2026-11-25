(** The selected-variable operational clause on the U1-fold raw carrier.
    Its indices retain the cutoff, original source, input certificate, input
    stream, output certificate, use log and remaining stream. The sole method
    forces all constructor endpoints. No result Analysis/Valid field occurs;
    generation of the supplied opaque replacement is an input-data guard. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  ResourceSourceLiftBinary.
Import ListNotations.
Module ResourceSubstitutionNativeSelected.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier.

Definition Nil := NClosed(atom GEmpty).
Definition Cons x xs := Node(NClosed(atom GExtend))(Node x xs).
Definition SourceVariable k := Node(NClosed(atom TVar))k.
Definition ProofVariable A := Node(NClosed(atom CVar))A.
Definition LogOne A q := Cons(Node A q)Nil.
Definition indices := [(0,C);(1,C);(2,C);(3,C);(4,C);(5,C);(6,C)].
Definition payloads := [(10,C);(11,C);(12,C);(13,C)].
Definition guards := [(20,ResourceSourceLiftBinary.ResourceSourceLiftBinary.Num(NVar 10));
  (21,G(NVar 11));(22,G(NVar 12));(23,G(NVar 13))].
Definition args := payloads++guards.
Definition outputs := [NVar 10;SourceVariable(NVar 10);ProofVariable(NVar 11);
  Cons(NVar 12)(NVar 13);NVar 12;LogOne(NVar 11)(NVar 12);NVar 13].
Definition predicate := npis indices(NSort 6).
Definition method := npis args(napps(NVar 30)outputs).
Definition fields := [(30,predicate);(31,method)].
Definition frame k m d stream out used rest := npis fields
  (napps(NVar 30)[k;m;d;stream;out;used;rest]).
Definition family_type := close(npis indices(NSort 10))eq_refl.
Definition family := close(nlams indices(frame(NVar 0)(NVar 1)(NVar 2)
  (NVar 3)(NVar 4)(NVar 5)(NVar 6)))eq_refl.
Definition Selected k m d stream out used rest :=
  napps(NClosed family)[k;m;d;stream;out;used;rest].
Definition constructor_type := close(npis args(napps(NClosed family)outputs))eq_refl.
Definition constructor := close(nlams(args++fields)
  (napps(NVar 31)(map NVar[10;11;12;13;20;21;22;23])))eq_refl.
Theorem family_type_sorted : Typed ε family_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem family_sorted : Typed ε family family_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem constructor_type_sorted : Typed ε constructor_type(𝓤 10).
Proof. RkCheck.certify_with 2048. Qed.
Theorem constructor_typed : Typed ε constructor constructor_type.
Proof. RkCheck.certify_with 2048. Qed.
End ResourceSubstitutionNativeSelected.
Print Assumptions ResourceSubstitutionNativeSelected.family_sorted.
Print Assumptions ResourceSubstitutionNativeSelected.constructor_type_sorted.
Print Assumptions ResourceSubstitutionNativeSelected.constructor_typed.
