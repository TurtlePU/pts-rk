(** Independent cutoff-index lifting. The three rules are exactly
    shift 0 i = i+1, shift (k+1) 0 = 0,
    shift (k+1) (i+1) = shift k i + 1.
    All binary edges are constructed C1 carry graphs. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceSourceLiftBinary SortedLambdaCheck.
Import ListNotations.
Module ResourceSourceLiftIndex.
Import CommonCodes Core Structural ResourceSourceLiftBinary.ResourceSourceLiftBinary.
Definition LR k i j := napps(NVar 600)[k;i;j].
Definition zero_args := [(10,C);(11,C);(12,Succ(NVar 10)(NVar 11))].
Definition zero_rule := npis zero_args(LR Zero(NVar 10)(NVar 11)).
Definition bound_args := [(10,C);(11,C);(12,Succ(NVar 10)(NVar 11))].
Definition bound_rule := npis bound_args(LR(NVar 11)Zero Zero).
Definition step_codes := [(10,C);(11,C);(12,C);(13,C);(14,C);(15,C)].
Definition step_edges := [(16,Succ(NVar 10)(NVar 13));
  (17,Succ(NVar 11)(NVar 14));(18,Succ(NVar 12)(NVar 15))].
Definition step_rule := npis(step_codes++step_edges++[(19,LR(NVar 10)(NVar 11)(NVar 12))])
  (LR(NVar 13)(NVar 14)(NVar 15)).
Definition fields := [(600,nArrow C(nArrow C(nArrow C(NSort 4))));
  (601,zero_rule);(602,bound_rule);(603,step_rule)].
Definition lifting := close(nlams[(0,C);(1,C);(2,C)]
  (npis fields(LR(NVar 0)(NVar 1)(NVar 2))))eq_refl.
Definition Lift k i j := napps(NClosed lifting)[k;i;j].
Definition use_lift h := napps h[NVar 600;NVar 601;NVar 602;NVar 603].
Definition zero_type := close(npis zero_args(Lift Zero(NVar 10)(NVar 11)))eq_refl.
Definition zero := close(nlams(zero_args++fields)(napps(NVar 601)[NVar 10;NVar 11;NVar 12]))eq_refl.
Definition bound_type := close(npis bound_args(Lift(NVar 11)Zero Zero))eq_refl.
Definition bound := close(nlams(bound_args++fields)(napps(NVar 602)[NVar 10;NVar 11;NVar 12]))eq_refl.
Definition step_args := step_codes++step_edges++[(19,Lift(NVar 10)(NVar 11)(NVar 12))].
Definition step_type := close(npis step_args(Lift(NVar 13)(NVar 14)(NVar 15)))eq_refl.
Definition step := close(nlams(step_args++fields)
  (napps(NVar 603)[NVar 10;NVar 11;NVar 12;NVar 13;NVar 14;NVar 15;
    NVar 16;NVar 17;NVar 18;use_lift(NVar 19)]))eq_refl.
Theorem lifting_sorted : Typed ε lifting
  (Arrow BranchingCarrier.BranchingCarrier.carrier
    (Arrow BranchingCarrier.BranchingCarrier.carrier
      (Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 10)))).
Proof. RkCheck.certify_with 1024. Qed.
Theorem zero_typed : Typed ε zero zero_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem bound_typed : Typed ε bound bound_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem step_type_sorted : Typed ε step_type(𝓤 11).
Proof. RkCheck.certify_with 1024. Qed.
Theorem step_typed : Typed ε step step_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound 4096 step ε step_type 11);
   [constructor|exact step_type_sorted|]. vm_compute;reflexivity.
Qed.

Definition endpoint (which:nat) (k i j:named) := match which with 0=>k|1=>i|_=>j end.
Definition consumer_args := [(0,C);(1,C);(2,C);(3,Lift(NVar 0)(NVar 1)(NVar 2))].
Definition generation_type which := close(npis consumer_args
  (BranchingCarrier.BranchingCarrier.G(endpoint which(NVar 0)(NVar 1)(NVar 2))))
  (ltac:(destruct which as[|[|]];reflexivity)).
Definition generation_motive which := nlams[(10,C);(11,C);(12,C)]
  (NApp(NVar 200)(endpoint which(NVar 10)(NVar 11)(NVar 12))).
Definition edge_generation output x y h := BranchingCarrier.BranchingCarrier.use_guard
  (napps(NClosed(succ_generation output))[x;y;h]).
Definition generation_zero which := nlams zero_args(match which with
  |0=>NVar 300|1=>edge_generation false(NVar 10)(NVar 11)(NVar 12)
  |_=>edge_generation true(NVar 10)(NVar 11)(NVar 12)end).
Definition generation_bound which := nlams bound_args(match which with
  |0=>edge_generation true(NVar 10)(NVar 11)(NVar 12)|_=>NVar 300 end).
Definition generation_step which := nlams(step_codes++step_edges++
  [(19,NApp(NVar 200)(endpoint which(NVar 10)(NVar 11)(NVar 12)))])
  (edge_generation true(endpoint which(NVar 10)(NVar 11)(NVar 12))
    (endpoint which(NVar 13)(NVar 14)(NVar 15))(endpoint which(NVar 16)(NVar 17)(NVar 18))).
Definition generation which := close(nlams(consumer_args++BranchingCarrier.BranchingCarrier.gen_fields)
  (napps(NVar 3)[generation_motive which;generation_zero which;
    generation_bound which;generation_step which]))
  (ltac:(destruct which as[|[|]];reflexivity)).
Theorem generation_typed which : Typed ε(generation which)(generation_type which).
Proof. destruct which as[|[|]];RkCheck.certify_with 4096. Qed.

(** Return actual old Num witnesses by opening its output algebra before
    the U4 index fold. No numeric validity is a graph admission field. *)
Definition down x := ResourceCarrierBridge.ResourceCarrierBridge.Down x.
Definition old_num x := InternalBinary.InternalBinary.Num(down x).
Definition old_number_type which := close(npis consumer_args
  (old_num(endpoint which(NVar 0)(NVar 1)(NVar 2))))
  (ltac:(destruct which as[|[|]];reflexivity)).
(* Local rule indices 10..19 would shadow the opened old Num algebra.
   Rename its three parameters to 700..702 before installing the fold. *)
Definition number_fields := [(700,nArrow (NClosed InternalCarrier.InternalCarrier.carrier)(NSort 4));
  (701,NApp(NVar 700)(NClosed(InternalCarrier.InternalCarrier.atom NZero)));
  (702,npis[(703,(NClosed InternalCarrier.InternalCarrier.carrier));
    (704,InternalBinary.InternalBinary.Pos(NVar 703))](NApp(NVar 700)(NVar 703)))].
Definition old_edge (output:bool) x y h := napps
  (napps(NClosed(if output then InternalBinary.InternalBinary.succ_output
    else InternalBinary.InternalBinary.succ_input))
    [down x;down y;napps(NClosed succ_old)[x;y;h]])[NVar 700;NVar 701;NVar 702].
Definition old_motive which := nlams[(10,C);(11,C);(12,C)]
  (NApp(NVar 700)(down(endpoint which(NVar 10)(NVar 11)(NVar 12)))).
Definition old_zero which := nlams zero_args(match which with
  |0=>NVar 701|1=>old_edge false(NVar 10)(NVar 11)(NVar 12)
  |_=>old_edge true(NVar 10)(NVar 11)(NVar 12)end).
Definition old_bound which := nlams bound_args(match which with
  |0=>old_edge true(NVar 10)(NVar 11)(NVar 12)|_=>NVar 701 end).
Definition old_step which := nlams(step_codes++step_edges++
  [(19,NApp(NVar 700)(down(endpoint which(NVar 10)(NVar 11)(NVar 12))))])
  (old_edge true(endpoint which(NVar 10)(NVar 11)(NVar 12))
    (endpoint which(NVar 13)(NVar 14)(NVar 15))(endpoint which(NVar 16)(NVar 17)(NVar 18))).
Definition old_number which := close(nlams(consumer_args++number_fields)
  (napps(NVar 3)[old_motive which;old_zero which;old_bound which;old_step which]))
  (ltac:(destruct which as[|[|]];reflexivity)).
Theorem old_number_typed which : Typed ε(old_number which)(old_number_type which).
Proof. destruct which as[|[|]];RkCheck.certify_with 4096. Qed.
End ResourceSourceLiftIndex.
Print Assumptions ResourceSourceLiftIndex.lifting_sorted.
Print Assumptions ResourceSourceLiftIndex.step_typed.
Print Assumptions ResourceSourceLiftIndex.generation_typed.
Print Assumptions ResourceSourceLiftIndex.old_number_typed.
