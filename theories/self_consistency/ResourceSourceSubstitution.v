(** Independent annotated substitution on the U1-fold resource carrier.
    The replacement v is already lifted to the current cutoff. Binders
    transform the annotation at k,v and the body at successor k and an
    independently lifted v. No output generation, scope, Analysis or Valid
    evidence is a constructor premise. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceSourceLiftIndex
  ResourceSourceLift SortedLambdaCheck.
Import ListNotations.
Module ResourceSourceSubstitution.
Import CommonCodes Core Structural ResourceSourceLiftBinary.ResourceSourceLiftBinary.

Definition Unary t x := BranchingCarrier.BranchingCarrier.Node
  (NClosed(BranchingCarrier.BranchingCarrier.atom t))x.
Definition Binary t x y := Unary t(BranchingCarrier.BranchingCarrier.Node x y).
Definition indices := [(0,C);(1,C);(2,C);(3,C)].
Definition SR k v t u := napps(NVar 800)[k;v;t;u].

Definition sort_args := [(10,C);(11,C);(12,C);(13,Num(NVar 12))].
Definition sort_rule := npis sort_args
  (SR(NVar 10)(NVar 11)(Unary TSort(NVar 12))(Unary TSort(NVar 12))).
Definition selected_args := [(10,C);(11,C);(12,Num(NVar 10));
  (13,BranchingCarrier.BranchingCarrier.G(NVar 11))].
Definition selected_rule := npis selected_args
  (SR(NVar 10)(NVar 11)(Unary TVar(NVar 10))(NVar 11)).
Definition other_args := [(10,C);(11,C);(12,C);(13,C);
  (14,ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift(NVar 10)(NVar 13)(NVar 12))].
Definition other_rule := npis other_args
  (SR(NVar 10)(NVar 11)(Unary TVar(NVar 12))(Unary TVar(NVar 13))).
Definition binder_codes := [(10,C);(11,C);(12,C);(13,C);
  (14,C);(15,C);(16,C);(17,C)].
Definition binder_edge := [(18,Succ(NVar 10)(NVar 11));
  (19,ResourceSourceLift.ResourceSourceLift.Lift Zero(NVar 12)(NVar 13))].
Definition binder_rule tag := npis(binder_codes++binder_edge++
  [(20,SR(NVar 10)(NVar 12)(NVar 14)(NVar 15));
   (21,SR(NVar 11)(NVar 13)(NVar 16)(NVar 17))])
  (SR(NVar 10)(NVar 12)(Binary tag(NVar 14)(NVar 16))
    (Binary tag(NVar 15)(NVar 17))).
Definition app_codes := [(10,C);(11,C);(12,C);(13,C);(14,C);(15,C)].
Definition app_rule := npis(app_codes++
  [(16,SR(NVar 10)(NVar 11)(NVar 12)(NVar 13));
   (17,SR(NVar 10)(NVar 11)(NVar 14)(NVar 15))])
  (SR(NVar 10)(NVar 11)(Binary TApp(NVar 12)(NVar 14))
    (Binary TApp(NVar 13)(NVar 15))).
Definition fields := [(800,nArrow C(nArrow C(nArrow C(nArrow C(NSort 4)))));
  (801,sort_rule);(802,selected_rule);(803,other_rule);
  (804,binder_rule TPi);(805,binder_rule TLam);(806,app_rule)].
Definition substitution_type := close(npis indices(NSort 14))eq_refl.
Definition substitution := close(nlams indices
  (npis fields(SR(NVar 0)(NVar 1)(NVar 2)(NVar 3))))eq_refl.
Definition Subst k v t u := napps(NClosed substitution)[k;v;t;u].
Definition use_subst h := napps h
  [NVar 800;NVar 801;NVar 802;NVar 803;NVar 804;NVar 805;NVar 806].

Definition sort_type := close(npis sort_args
  (Subst(NVar 10)(NVar 11)(Unary TSort(NVar 12))(Unary TSort(NVar 12))))eq_refl.
Definition sort := close(nlams(sort_args++fields)
  (napps(NVar 801)[NVar 10;NVar 11;NVar 12;NVar 13]))eq_refl.
Definition selected_type := close(npis selected_args
  (Subst(NVar 10)(NVar 11)(Unary TVar(NVar 10))(NVar 11)))eq_refl.
Definition selected := close(nlams(selected_args++fields)
  (napps(NVar 802)[NVar 10;NVar 11;NVar 12;NVar 13]))eq_refl.
Definition other_type := close(npis other_args
  (Subst(NVar 10)(NVar 11)(Unary TVar(NVar 12))(Unary TVar(NVar 13))))eq_refl.
Definition other := close(nlams(other_args++fields)
  (napps(NVar 803)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14]))eq_refl.
Definition binder_args := binder_codes++binder_edge++
  [(20,Subst(NVar 10)(NVar 12)(NVar 14)(NVar 15));
   (21,Subst(NVar 11)(NVar 13)(NVar 16)(NVar 17))].
Definition binder_type (product:bool) := close(npis binder_args
  (Subst(NVar 10)(NVar 12)(Binary(if product then TPi else TLam)(NVar 14)(NVar 16))
    (Binary(if product then TPi else TLam)(NVar 15)(NVar 17))))
  (ltac:(destruct product;reflexivity)).
Definition binder (product:bool) := close(nlams(binder_args++fields)
  (napps(NVar(if product then 804 else 805))
    [NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;NVar 16;NVar 17;
     NVar 18;NVar 19;use_subst(NVar 20);use_subst(NVar 21)]))
  (ltac:(destruct product;reflexivity)).
Definition app_args := app_codes++
  [(16,Subst(NVar 10)(NVar 11)(NVar 12)(NVar 13));
   (17,Subst(NVar 10)(NVar 11)(NVar 14)(NVar 15))].
Definition app_type := close(npis app_args
  (Subst(NVar 10)(NVar 11)(Binary TApp(NVar 12)(NVar 14))
    (Binary TApp(NVar 13)(NVar 15))))eq_refl.
Definition application := close(nlams(app_args++fields)
  (napps(NVar 806)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;
    use_subst(NVar 16);use_subst(NVar 17)]))eq_refl.

Theorem substitution_type_sorted : Typed ε substitution_type(𝓤 4).
Proof. RkCheck.certify_with 1024. Qed.
Theorem substitution_sorted : Typed ε substitution substitution_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem sort_type_sorted : Typed ε sort_type(𝓤 14).
Proof. RkCheck.certify_with 4096. Qed.
Theorem sort_typed : Typed ε sort sort_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 sort ε sort_type 14);
   [constructor|exact sort_type_sorted|]. vm_compute;reflexivity.
Qed.
Theorem selected_type_sorted : Typed ε selected_type(𝓤 14).
Proof. RkCheck.certify_with 4096. Qed.
Theorem selected_typed : Typed ε selected selected_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 selected ε selected_type 14);
   [constructor|exact selected_type_sorted|]. vm_compute;reflexivity.
Qed.
Theorem other_type_sorted : Typed ε other_type(𝓤 14).
Proof. RkCheck.certify_with 4096. Qed.
Theorem other_typed : Typed ε other other_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 other ε other_type 14);
   [constructor|exact other_type_sorted|]. vm_compute;reflexivity.
Qed.
Theorem binder_type_sorted product : Typed ε(binder_type product)(𝓤 15).
Proof. destruct product;RkCheck.certify_with 4096. Qed.
Theorem binder_typed product : Typed ε(binder product)(binder_type product).
Proof.
 destruct product;
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 _ _ _ 15);
   [constructor|exact(binder_type_sorted true)| |constructor|exact(binder_type_sorted false)|];
   vm_compute;reflexivity.
Qed.
Theorem app_type_sorted : Typed ε app_type(𝓤 15).
Proof. RkCheck.certify_with 4096. Qed.
Theorem application_typed : Typed ε application app_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 application ε app_type 15);
   [constructor|exact app_type_sorted|]. vm_compute;reflexivity.
Qed.
End ResourceSourceSubstitution.
Print Assumptions ResourceSourceSubstitution.substitution_sorted.
Print Assumptions ResourceSourceSubstitution.sort_typed.
Print Assumptions ResourceSourceSubstitution.selected_typed.
Print Assumptions ResourceSourceSubstitution.other_typed.
Print Assumptions ResourceSourceSubstitution.binder_typed.
Print Assumptions ResourceSourceSubstitution.application_typed.
