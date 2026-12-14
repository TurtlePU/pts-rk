(** Independent consumers of annotated source substitution.  Generation
    opens the existing Gen4 algebra before folding the operational graph.
    Output extraction reconstructs the constructor payloads and recursive
    results; it never returns the graph's displayed output index. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
 DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
 ResourceSourceLiftBinary ResourceSourceLiftIndex ResourceSourceSubstitution
 SortedLambdaCheck.
Import ListNotations.

Module ResourceSourceSubstitutionConsumers.
Import CommonCodes Core Structural BranchingCarrier.BranchingCarrier
 ResourceSourceSubstitution.ResourceSourceSubstitution.

Definition choose (output : bool) (source target : named) :=
 if output then target else source.
Definition endpoints := indices ++
 [(4,Subst(NVar 0)(NVar 1)(NVar 2)(NVar 3))].
Definition generation_type output := close(npis endpoints
 (G(choose output(NVar 2)(NVar 3))))
 (ltac:(destruct output;reflexivity)).
Definition GAtom t := NVar(300+InternalCarrier.InternalCarrier.tag_number t).
Definition GNode x y hx hy := napps(NVar 205)[x;y;hx;hy].
Definition GUnary t x hx := GNode(NClosed(atom t))x(GAtom t)hx.
Definition GBinary t x y hx hy := GUnary t(Node x y)(GNode x y hx hy).
Definition number_generation x h := use_guard
 (napps(NClosed ResourceSourceLiftBinary.ResourceSourceLiftBinary.num_generation)[x;h]).

Definition generation_motive output := nlams indices
 (NApp(NVar 200)(choose output(NVar 2)(NVar 3))).
Definition generation_sort := nlams sort_args
 (GUnary TSort(NVar 12)(number_generation(NVar 12)(NVar 13))).
Definition generation_selected (output : bool) := nlams selected_args
 (if output then use_guard(NVar 13)
  else GUnary TVar(NVar 10)(number_generation(NVar 10)(NVar 12))).
Definition generation_other (output : bool) := nlams other_args
 (GUnary TVar(choose output(NVar 12)(NVar 13))
  (use_guard(napps(NClosed(ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation
    (if output then 1 else 2)))[NVar 10;NVar 13;NVar 12;NVar 14]))).
Definition generation_binder output t := nlams
 (binder_codes++binder_edge++
  [(20,NApp(NVar 200)(choose output(NVar 14)(NVar 15)));
   (21,NApp(NVar 200)(choose output(NVar 16)(NVar 17)))])
 (GBinary t(choose output(NVar 14)(NVar 15))
  (choose output(NVar 16)(NVar 17))(NVar 20)(NVar 21)).
Definition generation_app output := nlams
 (app_codes++
  [(16,NApp(NVar 200)(choose output(NVar 12)(NVar 13)));
   (17,NApp(NVar 200)(choose output(NVar 14)(NVar 15)))])
 (GBinary TApp(choose output(NVar 12)(NVar 13))
  (choose output(NVar 14)(NVar 15))(NVar 16)(NVar 17)).
Definition generation output := close(nlams(endpoints++gen_fields)
 (napps(NVar 4)[generation_motive output;generation_sort;
  generation_selected output;generation_other output;
  generation_binder output TPi;generation_binder output TLam;generation_app output]))
 (ltac:(destruct output;reflexivity)).

Theorem generation_type_sorted output :
 Typed ε(generation_type output)(𝓤 15).
Proof. destruct output;RkCheck.certify_with 4096. Qed.
Theorem generation_typed output :
 Typed ε(generation output)(generation_type output).
Proof.
 destruct output;
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 8192 _ _ _ 15);
 [constructor|exact(generation_type_sorted true)|
  |constructor|exact(generation_type_sorted false)|];vm_compute;reflexivity.
Qed.

(** C1 has exact rank3.  Its inhabited arrow to itself has exact rank4,
    matching the operational motive without a cumulative universe rule. *)
Definition padded_data := nArrow C C.
Definition dummy := NClosed(atom NZero).
Definition extract_sort := nlams(sort_args++[(900,C)])
 (Unary TSort(NVar 12)).
Definition extract_selected := nlams(selected_args++[(900,C)])(NVar 11).
Definition extract_other := nlams(other_args++[(900,C)])(Unary TVar(NVar 13)).
Definition extract_binder t := nlams
 (binder_codes++binder_edge++[(20,padded_data);(21,padded_data);(900,C)])
 (Binary t(NApp(NVar 20)(NVar 900))(NApp(NVar 21)(NVar 900))).
Definition extract_app := nlams
 (app_codes++[(16,padded_data);(17,padded_data);(900,C)])
 (Binary TApp(NApp(NVar 16)(NVar 900))(NApp(NVar 17)(NVar 900))).
Definition extract_type := close(npis endpoints C)eq_refl.
Definition extract := close(nlams endpoints
 (NApp(napps(NVar 4)[nlams indices padded_data;extract_sort;extract_selected;
  extract_other;extract_binder TPi;extract_binder TLam;extract_app])dummy))eq_refl.

Theorem extract_type_sorted : Typed ε extract_type(𝓤 15).
Proof. RkCheck.certify_with 4096. Qed.
Theorem extract_typed : Typed ε extract extract_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  8192 extract ε extract_type 15);
 [constructor|exact extract_type_sorted|vm_compute;reflexivity].
Qed.
End ResourceSourceSubstitutionConsumers.
Print Assumptions ResourceSourceSubstitutionConsumers.generation_type_sorted.
Print Assumptions ResourceSourceSubstitutionConsumers.generation_typed.
Print Assumptions ResourceSourceSubstitutionConsumers.extract_type_sorted.
Print Assumptions ResourceSourceSubstitutionConsumers.extract_typed.
