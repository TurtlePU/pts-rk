(** C1 binary syntax and literal carry evidence. No output-generation field.
    The successor motive is exactly U6, allowing its old-carrier operation
    interpretation; opened Gen4 outputs are explicitly padded to that rank. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier
  InternalCarrier ResourceCarrierBridge InternalBinary.
Import ListNotations.
Module ResourceSourceLiftBinary.
Import CommonCodes Core Structural.
Definition C := BranchingCarrier.BranchingCarrier.C.
Definition Zero := NClosed(BranchingCarrier.BranchingCarrier.atom NZero).
Definition One := NClosed(BranchingCarrier.BranchingCarrier.atom POne).
Definition Bit (side : bool) x := BranchingCarrier.BranchingCarrier.Node
  (NClosed(BranchingCarrier.BranchingCarrier.atom(if side then PEven else POdd)))x.

Definition pos_step_case (side : bool) := npis[(11,C);(12,NApp(NVar 10)(NVar 11))]
  (NApp(NVar 10)(Bit side(NVar 11))).
Definition pos_fields := [(10,nArrow C(NSort 4));(13,NApp(NVar 10)One);
  (14,pos_step_case true);(15,pos_step_case false)].
Definition positive := close(NLam 0 C(npis pos_fields(NApp(NVar 10)(NVar 0))))eq_refl.
Definition Pos x := NApp(NClosed positive)x.
Definition pos_one := close(nlams pos_fields(NVar 13))eq_refl.
Definition pos_step_type (side : bool) := close(npis[(0,C);(1,Pos(NVar 0))]
  (Pos(Bit side(NVar 0))))(ltac:(destruct side;reflexivity)).
Definition pos_step (side : bool) := close(nlams([(0,C);(1,Pos(NVar 0))]++pos_fields)
  (napps(NVar(if side then 14 else 15))[NVar 0;
    napps(NVar 1)[NVar 10;NVar 13;NVar 14;NVar 15]]))
  (ltac:(destruct side;reflexivity)).
Theorem positive_sorted : Typed ε positive
  (Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 6)).
Proof. RkCheck.certify_with 512. Qed.
Theorem pos_one_typed : Typed ε pos_one
  (app positive(BranchingCarrier.BranchingCarrier.atom POne)).
Proof. RkCheck.certify_with 512. Qed.
Theorem pos_step_type_sorted side : Typed ε(pos_step_type side)(𝓤 7).
Proof. destruct side;RkCheck.certify_with 512. Qed.
Theorem pos_step_typed side : Typed ε(pos_step side)(pos_step_type side).
Proof. destruct side;RkCheck.certify_with 1024. Qed.

Definition pos_generation_type := close(npis[(0,C);(1,Pos(NVar 0))]
  (BranchingCarrier.BranchingCarrier.G(NVar 0)))eq_refl.
Definition pos_generation_case (side : bool) := nlams
  [(11,C);(12,NApp(NVar 200)(NVar 11))]
  (napps(NVar 205)[NClosed(BranchingCarrier.BranchingCarrier.atom
    (if side then PEven else POdd));NVar 11;
    NVar(if side then 302 else 303);NVar 12]).
Definition pos_generation := close(nlams
  ([(0,C);(1,Pos(NVar 0))]++BranchingCarrier.BranchingCarrier.gen_fields)
  (napps(NVar 1)[NVar 200;NVar 301;
    pos_generation_case true;pos_generation_case false]))eq_refl.
Theorem pos_generation_type_sorted : Typed ε pos_generation_type(𝓤 7).
Proof. RkCheck.certify_with 512. Qed.
Theorem pos_generation_typed : Typed ε pos_generation pos_generation_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition num_fields := [(40,nArrow C(NSort 4));(41,NApp(NVar 40)Zero);
  (42,npis[(43,C);(44,Pos(NVar 43))](NApp(NVar 40)(NVar 43)))].
Definition number := close(NLam 0 C(npis num_fields(NApp(NVar 40)(NVar 0))))eq_refl.
Definition Num x := NApp(NClosed number)x.
Definition num_zero := close(nlams num_fields(NVar 41))eq_refl.
Definition num_positive_type := close(npis[(0,C);(1,Pos(NVar 0))](Num(NVar 0)))eq_refl.
Definition num_positive := close(nlams([(0,C);(1,Pos(NVar 0))]++num_fields)
  (napps(NVar 42)[NVar 0;NVar 1]))eq_refl.
Theorem number_sorted : Typed ε number(Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 8)).
Proof. RkCheck.certify_with 512. Qed.
Theorem num_zero_typed : Typed ε num_zero(app number(BranchingCarrier.BranchingCarrier.atom NZero)).
Proof. RkCheck.certify_with 512. Qed.
Theorem num_positive_typed : Typed ε num_positive num_positive_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition num_generation_type := close(npis[(0,C);(1,Num(NVar 0))]
  (BranchingCarrier.BranchingCarrier.G(NVar 0)))eq_refl.
Definition num_generation := close(nlams([(0,C);(1,Num(NVar 0))]++
  BranchingCarrier.BranchingCarrier.gen_fields)
  (napps(NVar 1)[NVar 200;NVar 300;nlams[(43,C);(44,Pos(NVar 43))]
    (BranchingCarrier.BranchingCarrier.use_guard(napps(NClosed pos_generation)[NVar 43;NVar 44]))]))eq_refl.
Theorem num_generation_typed : Typed ε num_generation num_generation_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition SR x y := napps(NVar 20)[x;y].
Definition succ_even_case := npis[(11,C);(12,Pos(NVar 11))]
  (SR(Bit true(NVar 11))(Bit false(NVar 11))).
Definition succ_odd_case := npis[(11,C);(16,C);(12,Pos(NVar 11));
  (17,SR(NVar 11)(NVar 16))](SR(Bit false(NVar 11))(Bit true(NVar 16))).
Definition succ_fields := [(20,nArrow C(nArrow C(NSort 6)));
  (21,SR Zero One);(22,SR One(Bit true One));
  (23,succ_even_case);(24,succ_odd_case)].
Definition successor := close(nlams[(0,C);(1,C)]
  (npis succ_fields(SR(NVar 0)(NVar 1))))eq_refl.
Definition Succ x y := napps(NClosed successor)[x;y].
Definition succ_zero := close(nlams succ_fields(NVar 21))eq_refl.
Definition succ_one := close(nlams succ_fields(NVar 22))eq_refl.
Definition succ_even_type := close(npis[(0,C);(1,Pos(NVar 0))]
  (Succ(Bit true(NVar 0))(Bit false(NVar 0))))eq_refl.
Definition succ_even := close(nlams([(0,C);(1,Pos(NVar 0))]++succ_fields)
  (napps(NVar 23)[NVar 0;NVar 1]))eq_refl.
Definition succ_odd_type := close(npis[(0,C);(1,C);(2,Pos(NVar 0));
  (3,Succ(NVar 0)(NVar 1))](Succ(Bit false(NVar 0))(Bit true(NVar 1))))eq_refl.
Definition succ_odd := close(nlams([(0,C);(1,C);(2,Pos(NVar 0));
  (3,Succ(NVar 0)(NVar 1))]++succ_fields)
  (napps(NVar 24)[NVar 0;NVar 1;NVar 2;
    napps(NVar 3)[NVar 20;NVar 21;NVar 22;NVar 23;NVar 24]]))eq_refl.
Theorem successor_sorted : Typed ε successor
  (Arrow BranchingCarrier.BranchingCarrier.carrier
    (Arrow BranchingCarrier.BranchingCarrier.carrier(𝓤 8))).
Proof. RkCheck.certify_with 1024. Qed.
Theorem succ_zero_typed : Typed ε succ_zero
  (close(Succ Zero One)eq_refl).
Proof. RkCheck.certify_with 1024. Qed.
Theorem succ_one_typed : Typed ε succ_one
  (close(Succ One(Bit true One))eq_refl).
Proof. RkCheck.certify_with 1024. Qed.
Theorem succ_even_type_sorted : Typed ε succ_even_type(𝓤 8).
Proof. RkCheck.certify_with 1024. Qed.
Theorem succ_even_typed : Typed ε succ_even succ_even_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem succ_odd_type_sorted : Typed ε succ_odd_type(𝓤 9).
Proof. RkCheck.certify_with 1024. Qed.
Theorem succ_odd_typed : Typed ε succ_odd succ_odd_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition unit5 := close(NPi 90(NSort 4)(nArrow(NVar 90)(NVar 90)))eq_refl.
Definition star5 := close(nlams[(90,NSort 4);(91,NVar 90)](NVar 91))eq_refl.
Theorem unit5_sorted : Typed ε unit5(𝓤 5).
Proof. RkCheck.certify_with 64. Qed.
Theorem star5_typed : Typed ε star5 unit5.
Proof. RkCheck.certify_with 64. Qed.
Definition selected (output : bool) (x y : named) := if output then y else x.
Definition padded x := nArrow(NClosed unit5)(NApp(NVar 200)x).
Definition succ_generation_motive output := nlams[(11,C);(16,C)]
  (padded(selected output(NVar 11)(NVar 16))).
Definition generated_bit (side : bool) x hx := napps(NVar 205)
  [NClosed(BranchingCarrier.BranchingCarrier.atom(if side then PEven else POdd));
   x;NVar(if side then 302 else 303);hx].
Definition pos_use x h := BranchingCarrier.BranchingCarrier.use_guard
  (napps(NClosed pos_generation)[x;h]).
Definition succ_generation_zero (output : bool) := NLam 19(NClosed unit5)
  (NVar(if output then 301 else 300)).
Definition succ_generation_one (output : bool) := NLam 19(NClosed unit5)
  (if output then generated_bit true One(NVar 301) else NVar 301).
Definition succ_generation_even output := nlams[(11,C);(12,Pos(NVar 11));
  (19,NClosed unit5)](generated_bit (negb output)(NVar 11)(pos_use(NVar 11)(NVar 12))).
Definition succ_generation_odd output := nlams[(11,C);(16,C);(12,Pos(NVar 11));
  (17,padded(selected output(NVar 11)(NVar 16)));(19,NClosed unit5)]
  (generated_bit output(selected output(NVar 11)(NVar 16))(NApp(NVar 17)(NVar 19))).
Definition succ_generation_type output := close(npis[(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))]
  (BranchingCarrier.BranchingCarrier.G(selected output(NVar 0)(NVar 1))))
  (ltac:(destruct output;reflexivity)).
Definition succ_generation output := close(nlams
  ([(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))]++BranchingCarrier.BranchingCarrier.gen_fields)
  (NApp(napps(NVar 2)[succ_generation_motive output;succ_generation_zero output;
    succ_generation_one output;succ_generation_even output;succ_generation_odd output])
    (NClosed star5)))(ltac:(destruct output;reflexivity)).
Theorem succ_generation_type_sorted output : Typed ε(succ_generation_type output)(𝓤 9).
Proof. destruct output;RkCheck.certify_with 1024. Qed.
Theorem succ_generation_typed output : Typed ε(succ_generation output)(succ_generation_type output).
Proof. destruct output;RkCheck.certify_with 4096. Qed.

(** Compatibility uses actual old operation constructors, never a desired
    successor or generation result as a premise. *)
Definition old_pos x := InternalBinary.InternalBinary.Pos(ResourceCarrierBridge.ResourceCarrierBridge.Down x).
Definition pos_old_type := close(npis[(0,C);(1,Pos(NVar 0))](old_pos(NVar 0)))eq_refl.
Definition pos_old_step side := nlams[(11,C);(12,old_pos(NVar 11))]
  (napps(NClosed(InternalBinary.InternalBinary.pos_step side))
    [ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);NVar 12]).
Definition pos_old := close(nlams[(0,C);(1,Pos(NVar 0))]
  (napps(NVar 1)[NLam 11 C(old_pos(NVar 11));NClosed InternalBinary.InternalBinary.pos_one;
    pos_old_step true;pos_old_step false]))eq_refl.
Theorem pos_old_typed : Typed ε pos_old pos_old_type.
Proof. RkCheck.certify_with 4096. Qed.
Definition old_succ x y := InternalBinary.InternalBinary.Succ
  (ResourceCarrierBridge.ResourceCarrierBridge.Down x)(ResourceCarrierBridge.ResourceCarrierBridge.Down y).
Definition succ_old_type := close(npis[(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))]
  (old_succ(NVar 0)(NVar 1)))eq_refl.
Definition old_motive := nlams[(11,C);(16,C)](napps(NVar 20)
  [ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);
   ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 16)]).
Definition old_even := nlams[(11,C);(12,Pos(NVar 11))]
  (napps(NVar 23)[ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);
    napps(NClosed pos_old)[NVar 11;NVar 12]]).
Definition old_odd := nlams[(11,C);(16,C);(12,Pos(NVar 11));
  (17,napps(NVar 20)[ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);
    ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 16)])]
  (napps(NVar 24)[ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 11);
    ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 16);
    napps(NClosed pos_old)[NVar 11;NVar 12];NVar 17]).
Definition succ_old := close(nlams([(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))]++
  InternalBinary.InternalBinary.succ_fields)
  (napps(NVar 2)[old_motive;NVar 21;NVar 22;old_even;old_odd]))eq_refl.
Theorem succ_old_typed : Typed ε succ_old succ_old_type.
Proof. RkCheck.certify_with 4096. Qed.
Definition num_old_type := close(npis[(0,C);(1,Num(NVar 0))]
  (InternalBinary.InternalBinary.Num(ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 0))))eq_refl.
Definition num_old := close(nlams([(0,C);(1,Num(NVar 0))]++InternalBinary.InternalBinary.num_fields)
  (napps(NVar 1)[NLam 43 C(NApp(NVar 10)(ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 43)));
    NVar 13;nlams[(43,C);(44,Pos(NVar 43))]
      (napps(NVar 14)[ResourceCarrierBridge.ResourceCarrierBridge.Down(NVar 43);
        napps(NClosed pos_old)[NVar 43;NVar 44]])]))eq_refl.
Theorem num_old_typed : Typed ε num_old num_old_type.
Proof. RkCheck.certify_with 4096. Qed.
End ResourceSourceLiftBinary.
Print Assumptions ResourceSourceLiftBinary.positive_sorted.
Print Assumptions ResourceSourceLiftBinary.pos_generation_typed.
Print Assumptions ResourceSourceLiftBinary.successor_sorted.
Print Assumptions ResourceSourceLiftBinary.succ_odd_typed.
Print Assumptions ResourceSourceLiftBinary.succ_generation_typed.
Print Assumptions ResourceSourceLiftBinary.succ_old_typed.
Print Assumptions ResourceSourceLiftBinary.num_generation_typed.
Print Assumptions ResourceSourceLiftBinary.num_old_typed.
