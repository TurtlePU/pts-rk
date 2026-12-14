(** Structural annotated source lifting at an arbitrary binary cutoff.
    A binder recursively transforms its annotation at k and its body at
    successor k. No target generation or target analysis is a premise. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceSourceLiftIndex SortedLambdaCheck.
Import ListNotations.
Module ResourceSourceLift.
Import CommonCodes Core Structural ResourceSourceLiftBinary.ResourceSourceLiftBinary.
Definition Unary t x := BranchingCarrier.BranchingCarrier.Node
  (NClosed(BranchingCarrier.BranchingCarrier.atom t))x.
Definition Binary t x y := Unary t(BranchingCarrier.BranchingCarrier.Node x y).
Definition SR k t u := napps(NVar 800)[k;t;u].
Definition sort_args := [(10,C);(11,C);(12,Num(NVar 11))].
Definition sort_rule := npis sort_args(SR(NVar 10)(Unary TSort(NVar 11))(Unary TSort(NVar 11))).
Definition var_args := [(10,C);(11,C);(12,C);
  (13,ResourceSourceLiftIndex.ResourceSourceLiftIndex.Lift(NVar 10)(NVar 11)(NVar 12))].
Definition var_rule := npis var_args(SR(NVar 10)(Unary TVar(NVar 11))(Unary TVar(NVar 12))).
Definition binder_codes := [(10,C);(11,C);(12,C);(13,C);(14,C);(15,C)].
Definition binder_edge := [(16,Succ(NVar 10)(NVar 11))].
Definition binder_rule t := npis(binder_codes++binder_edge++
  [(17,SR(NVar 10)(NVar 12)(NVar 13));(18,SR(NVar 11)(NVar 14)(NVar 15))])
  (SR(NVar 10)(Binary t(NVar 12)(NVar 14))(Binary t(NVar 13)(NVar 15))).
Definition app_codes := [(10,C);(11,C);(12,C);(13,C);(14,C)].
Definition app_rule := npis(app_codes++[(15,SR(NVar 10)(NVar 11)(NVar 12));
  (16,SR(NVar 10)(NVar 13)(NVar 14))])
  (SR(NVar 10)(Binary TApp(NVar 11)(NVar 13))(Binary TApp(NVar 12)(NVar 14))).
Definition fields := [(800,nArrow C(nArrow C(nArrow C(NSort 4))));
  (801,sort_rule);(802,var_rule);(803,binder_rule TPi);(804,binder_rule TLam);(805,app_rule)].
Definition lifting := close(nlams[(0,C);(1,C);(2,C)]
  (npis fields(SR(NVar 0)(NVar 1)(NVar 2))))eq_refl.
Definition Lift k t u := napps(NClosed lifting)[k;t;u].
Definition use_lift h := napps h[NVar 800;NVar 801;NVar 802;NVar 803;NVar 804;NVar 805].
Definition sort_type := close(npis sort_args
  (Lift(NVar 10)(Unary TSort(NVar 11))(Unary TSort(NVar 11))))eq_refl.
Definition sort := close(nlams(sort_args++fields)(napps(NVar 801)[NVar 10;NVar 11;NVar 12]))eq_refl.
Definition var_type := close(npis var_args
  (Lift(NVar 10)(Unary TVar(NVar 11))(Unary TVar(NVar 12))))eq_refl.
Definition variable := close(nlams(var_args++fields)
  (napps(NVar 802)[NVar 10;NVar 11;NVar 12;NVar 13]))eq_refl.
Definition binder_args := binder_codes++binder_edge++
  [(17,Lift(NVar 10)(NVar 12)(NVar 13));(18,Lift(NVar 11)(NVar 14)(NVar 15))].
Definition binder_type (product:bool) := close(npis binder_args
  (Lift(NVar 10)(Binary(if product then TPi else TLam)(NVar 12)(NVar 14))
    (Binary(if product then TPi else TLam)(NVar 13)(NVar 15))))
  (ltac:(destruct product;reflexivity)).
Definition binder (product:bool) := close(nlams(binder_args++fields)
  (napps(NVar(if product then 803 else 804))[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;
    NVar 16;use_lift(NVar 17);use_lift(NVar 18)]))
  (ltac:(destruct product;reflexivity)).
Definition app_args := app_codes++[(15,Lift(NVar 10)(NVar 11)(NVar 12));
  (16,Lift(NVar 10)(NVar 13)(NVar 14))].
Definition app_type := close(npis app_args
  (Lift(NVar 10)(Binary TApp(NVar 11)(NVar 13))(Binary TApp(NVar 12)(NVar 14))))eq_refl.
Definition application := close(nlams(app_args++fields)
  (napps(NVar 805)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;
    use_lift(NVar 15);use_lift(NVar 16)]))eq_refl.
Theorem lifting_sorted : Typed ε lifting
  (Arrow BranchingCarrier.BranchingCarrier.carrier
    (Arrow BranchingCarrier.BranchingCarrier.carrier
      (Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 12)))).
Proof. RkCheck.certify_with 2048. Qed.
Theorem sort_type_sorted : Typed ε sort_type(𝓤 12).
Proof. RkCheck.certify_with 1024. Qed.
Theorem sort_typed : Typed ε sort sort_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 sort ε sort_type 12);
   [constructor|exact sort_type_sorted|]. vm_compute;reflexivity.
Qed.
Theorem var_type_sorted : Typed ε var_type(𝓤 12).
Proof. RkCheck.certify_with 1024. Qed.
Theorem variable_typed : Typed ε variable var_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 variable ε var_type 12);
   [constructor|exact var_type_sorted|]. vm_compute;reflexivity.
Qed.
Theorem binder_type_sorted product : Typed ε(binder_type product)(𝓤 13).
Proof. destruct product;RkCheck.certify_with 2048. Qed.
Theorem binder_typed product : Typed ε(binder product)(binder_type product).
Proof.
 destruct product;
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 _ _ _ 13);
   [constructor|exact(binder_type_sorted true)| |constructor|exact(binder_type_sorted false)|];
   vm_compute;reflexivity.
Qed.
Theorem app_type_sorted : Typed ε app_type(𝓤 13).
Proof. RkCheck.certify_with 2048. Qed.
Theorem application_typed : Typed ε application app_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 application ε app_type 13);
   [constructor|exact app_type_sorted|]. vm_compute;reflexivity.
Qed.

Definition consumer_args := [(0,C);(1,C);(2,C);(3,Lift(NVar 0)(NVar 1)(NVar 2))].
Definition generation_type output := close(npis consumer_args
  (BranchingCarrier.BranchingCarrier.G(selected output(NVar 1)(NVar 2))))
  (ltac:(destruct output;reflexivity)).
Definition generation_motive output := nlams[(10,C);(11,C);(12,C)]
  (NApp(NVar 200)(selected output(NVar 11)(NVar 12))).
Definition gen_unary t x hx := napps(NVar 205)
  [NClosed(BranchingCarrier.BranchingCarrier.atom t);x;
    NVar(300+InternalCarrier.InternalCarrier.tag_number t);hx].
Definition gen_binary t x y hx hy := gen_unary t(BranchingCarrier.BranchingCarrier.Node x y)
  (napps(NVar 205)[x;y;hx;hy]).
Definition generation_sort := nlams sort_args
  (gen_unary TSort(NVar 11)(BranchingCarrier.BranchingCarrier.use_guard
    (napps(NClosed num_generation)[NVar 11;NVar 12]))).
Definition generation_var output := nlams var_args
  (gen_unary TVar(selected output(NVar 11)(NVar 12))
    (BranchingCarrier.BranchingCarrier.use_guard
      (napps(NClosed(ResourceSourceLiftIndex.ResourceSourceLiftIndex.generation(if output then 2 else 1)))
        [NVar 10;NVar 11;NVar 12;NVar 13]))).
Definition generation_binder output t := nlams(binder_codes++binder_edge++
  [(17,NApp(NVar 200)(selected output(NVar 12)(NVar 13)));
   (18,NApp(NVar 200)(selected output(NVar 14)(NVar 15)))])
  (gen_binary t(selected output(NVar 12)(NVar 13))(selected output(NVar 14)(NVar 15))(NVar 17)(NVar 18)).
Definition generation_app output := nlams(app_codes++
  [(15,NApp(NVar 200)(selected output(NVar 11)(NVar 12)));
   (16,NApp(NVar 200)(selected output(NVar 13)(NVar 14)))])
  (gen_binary TApp(selected output(NVar 11)(NVar 12))(selected output(NVar 13)(NVar 14))(NVar 15)(NVar 16)).
Definition generation output := close(nlams(consumer_args++BranchingCarrier.BranchingCarrier.gen_fields)
  (napps(NVar 3)[generation_motive output;generation_sort;generation_var output;
    generation_binder output TPi;generation_binder output TLam;generation_app output]))
  (ltac:(destruct output;reflexivity)).
Theorem generation_type_sorted output : Typed ε(generation_type output)(𝓤 13).
Proof. destruct output;RkCheck.certify_with 1024. Qed.
Theorem generation_typed output : Typed ε(generation output)(generation_type output).
Proof.
 destruct output;
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 _ _ _ 13);
   [constructor|exact(generation_type_sorted true)| |constructor|exact(generation_type_sorted false)|];
   vm_compute;reflexivity.
Qed.
End ResourceSourceLift.
Print Assumptions ResourceSourceLift.lifting_sorted.
Print Assumptions ResourceSourceLift.binder_typed.
Print Assumptions ResourceSourceLift.generation_typed.
