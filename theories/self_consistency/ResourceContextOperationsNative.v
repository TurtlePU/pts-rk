(** Original-PTS indexed context-operation families on C1. Binary guards are
    the EXISTING independent InternalBinary families, via the checked down map.
    Constructor premises are graph evidence only, never computed endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes BranchingCarrier ResourceCarrierBridge
  InternalBinary BinaryRealization ResourceContextOperations NamedTemplates NamedBeta.
Import ListNotations.
Module ResourceContextOperationsNative.
Import CommonCodes Core Structural.
Module BC := BranchingCarrier.BranchingCarrier.
Module D := ResourceCarrierBridge.ResourceCarrierBridge.
Module B := InternalBinary.InternalBinary.
Module BR := BinaryRealization.BinaryRealization.
Module R := ResourceContextOperations.ResourceContextOperations.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Definition C := BC.C.
Definition Nil := NClosed(BC.atom GEmpty).
Definition Occ i A := BC.Node i A.
Definition Cons i A g := BC.Node(NClosed(BC.atom GExtend))(BC.Node(Occ i A)g).
Definition TypeCons A As := BC.Node(NClosed(BC.atom GExtend))(BC.Node A As).
Definition Zero := NClosed(BC.atom NZero).
Definition Num i := B.Num(D.Down i).
Definition Pos i := B.Pos(D.Down i).
Definition Succ i j := B.Succ(D.Down i)(D.Down j).
Definition natural := close(NLam 0 C(Num(NVar 0)))eq_refl.
Definition positive := close(NLam 0 C(Pos(NVar 0)))eq_refl.
Definition successor := close(nlams[(0,C);(1,C)](Succ(NVar 0)(NVar 1)))eq_refl.
Theorem natural_sorted : Typed ε natural(Arrow BC.carrier(𝓤 6)).
Proof. RkCheck.certify_with 512. Qed.
Theorem positive_sorted : Typed ε positive(Arrow BC.carrier(𝓤 4)).
Proof. RkCheck.certify_with 512. Qed.
Theorem successor_sorted : Typed ε successor(Arrow BC.carrier(Arrow BC.carrier(𝓤 8))).
Proof. RkCheck.certify_with 512. Qed.

Definition context_fields := [(20,nArrow C(NSort 4));(21,NApp(NVar 20)Nil);
 (22,npis[(30,C);(31,C);(32,C);(33,Num(NVar 30));(34,NApp(NVar 20)(NVar 32))]
   (NApp(NVar 20)(Cons(NVar 30)(NVar 31)(NVar 32))))].
Definition context := close(NLam 0 C(npis context_fields(NApp(NVar 20)(NVar 0))))eq_refl.
Definition Ctx g := NApp(NClosed context)g.
Definition context_nil := close(nlams context_fields(NVar 21))eq_refl.
Definition context_cons_args := [(0,C);(1,C);(2,C);(3,Num(NVar 0));(4,Ctx(NVar 2))].
Definition context_cons_type := close(npis context_cons_args(Ctx(Cons(NVar 0)(NVar 1)(NVar 2))))eq_refl.
Definition context_cons := close(nlams(context_cons_args++context_fields)
 (napps(NVar 22)[NVar 0;NVar 1;NVar 2;NVar 3;napps(NVar 4)[NVar 20;NVar 21;NVar 22]]))eq_refl.
Theorem context_sorted : Typed ε context(Arrow BC.carrier(𝓤 8)).
Proof. RkCheck.certify_with 512. Qed.
Theorem context_nil_typed : Typed ε context_nil(app context(BC.atom GEmpty)).
Proof. RkCheck.certify_with 512. Qed.
Theorem context_cons_type_sorted : Typed ε context_cons_type(𝓤 9).
Proof. RkCheck.certify_with 512. Qed.
Theorem context_cons_typed : Typed ε context_cons context_cons_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition AR g d e := napps(NVar 20)[g;d;e].
Definition append_fields := [(20,nArrow C(nArrow C(nArrow C(NSort 4))));
 (21,npis[(30,C);(31,Ctx(NVar 30))](AR Nil(NVar 30)(NVar 30)));
 (22,npis[(30,C);(31,C);(32,C);(33,C);(34,C);(35,Num(NVar 30));(36,AR(NVar 32)(NVar 33)(NVar 34))]
  (AR(Cons(NVar 30)(NVar 31)(NVar 32))(NVar 33)(Cons(NVar 30)(NVar 31)(NVar 34))))].
Definition append := close(nlams[(0,C);(1,C);(2,C)]
 (npis append_fields(AR(NVar 0)(NVar 1)(NVar 2))))eq_refl.
Definition App g d e := napps(NClosed append)[g;d;e].
Definition append_nil_args := [(0,C);(1,Ctx(NVar 0))].
Definition append_nil_type := close(npis append_nil_args(App Nil(NVar 0)(NVar 0)))eq_refl.
Definition append_nil := close(nlams(append_nil_args++append_fields)(napps(NVar 21)[NVar 0;NVar 1]))eq_refl.
Definition append_cons_args := [(0,C);(1,C);(2,C);(3,C);(4,C);(5,Num(NVar 0));(6,App(NVar 2)(NVar 3)(NVar 4))].
Definition append_cons_type := close(npis append_cons_args
 (App(Cons(NVar 0)(NVar 1)(NVar 2))(NVar 3)(Cons(NVar 0)(NVar 1)(NVar 4))))eq_refl.
Definition append_cons := close(nlams(append_cons_args++append_fields)
 (napps(NVar 22)[NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;NVar 5;
  napps(NVar 6)[NVar 20;NVar 21;NVar 22]]))eq_refl.
Theorem append_sorted : Typed ε append(Arrow BC.carrier(Arrow BC.carrier(Arrow BC.carrier(𝓤 10)))).
Proof. RkCheck.certify_with 512. Qed.
Theorem append_nil_type_sorted : Typed ε append_nil_type(𝓤 10).
Proof. RkCheck.certify_with 512. Qed.
Theorem append_nil_typed : Typed ε append_nil append_nil_type.
Proof. RkCheck.certify_with 1024. Qed.
Theorem append_cons_type_sorted : Typed ε append_cons_type(𝓤 11).
Proof. RkCheck.certify_with 512. Qed.
Theorem append_cons_typed : Typed ε append_cons append_cons_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition QR g d := napps(NVar 20)[g;d].
Definition bound_fields := [(20,nArrow C(nArrow C(NSort 4)));(21,QR Nil Nil);
 (22,npis[(30,C);(31,C);(32,C);(33,QR(NVar 31)(NVar 32))]
  (QR(Cons Zero(NVar 30)(NVar 31))(TypeCons(NVar 30)(NVar 32))));
 (23,npis[(30,C);(31,C);(32,C);(33,C);(34,Pos(NVar 30));(35,QR(NVar 32)(NVar 33))]
  (QR(Cons(NVar 30)(NVar 31)(NVar 32))(NVar 33)))].
Definition bound := close(nlams[(0,C);(1,C)](npis bound_fields(QR(NVar 0)(NVar 1))))eq_refl.
Definition Bnd g d := napps(NClosed bound)[g;d].
Definition bound_nil := close(nlams bound_fields(NVar 21))eq_refl.
Definition bound_zero_args := [(0,C);(1,C);(2,C);(3,Bnd(NVar 1)(NVar 2))].
Definition bound_zero_type := close(npis bound_zero_args(Bnd(Cons Zero(NVar 0)(NVar 1))(TypeCons(NVar 0)(NVar 2))))eq_refl.
Definition bound_zero := close(nlams(bound_zero_args++bound_fields)
 (napps(NVar 22)[NVar 0;NVar 1;NVar 2;napps(NVar 3)[NVar 20;NVar 21;NVar 22;NVar 23]]))eq_refl.
Definition bound_positive_args := [(0,C);(1,C);(2,C);(3,C);(4,Pos(NVar 0));(5,Bnd(NVar 2)(NVar 3))].
Definition bound_positive_type := close(npis bound_positive_args(Bnd(Cons(NVar 0)(NVar 1)(NVar 2))(NVar 3)))eq_refl.
Definition bound_positive := close(nlams(bound_positive_args++bound_fields)
 (napps(NVar 23)[NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;napps(NVar 5)[NVar 20;NVar 21;NVar 22;NVar 23]]))eq_refl.
Theorem bound_sorted : Typed ε bound(Arrow BC.carrier(Arrow BC.carrier(𝓤 6))).
Proof. RkCheck.certify_with 512. Qed.
Theorem bound_nil_typed : Typed ε bound_nil(app(app bound(BC.atom GEmpty))(BC.atom GEmpty)).
Proof. RkCheck.certify_with 512. Qed.
Theorem bound_zero_type_sorted : Typed ε bound_zero_type(𝓤 7).
Proof. RkCheck.certify_with 512. Qed.
Theorem bound_zero_typed : Typed ε bound_zero bound_zero_type.
Proof. RkCheck.certify_with 1024. Qed.
Theorem bound_positive_type_sorted : Typed ε bound_positive_type(𝓤 7).
Proof. RkCheck.certify_with 512. Qed.
Theorem bound_positive_typed : Typed ε bound_positive bound_positive_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition outer_fields := [(20,nArrow C(nArrow C(NSort 4)));(21,QR Nil Nil);
 (22,npis[(30,C);(31,C);(32,C);(33,QR(NVar 31)(NVar 32))]
  (QR(Cons Zero(NVar 30)(NVar 31))(NVar 32)));
 (23,npis[(30,C);(31,C);(32,C);(33,C);(34,C);(35,Succ(NVar 31)(NVar 30));(36,QR(NVar 33)(NVar 34))]
  (QR(Cons(NVar 30)(NVar 32)(NVar 33))(Cons(NVar 31)(NVar 32)(NVar 34))))].
Definition outer := close(nlams[(0,C);(1,C)](npis outer_fields(QR(NVar 0)(NVar 1))))eq_refl.
Definition Out g d := napps(NClosed outer)[g;d].
Definition outer_nil := close(nlams outer_fields(NVar 21))eq_refl.
Definition outer_zero_args := [(0,C);(1,C);(2,C);(3,Out(NVar 1)(NVar 2))].
Definition outer_zero_type := close(npis outer_zero_args(Out(Cons Zero(NVar 0)(NVar 1))(NVar 2)))eq_refl.
Definition outer_zero := close(nlams(outer_zero_args++outer_fields)
 (napps(NVar 22)[NVar 0;NVar 1;NVar 2;napps(NVar 3)[NVar 20;NVar 21;NVar 22;NVar 23]]))eq_refl.
Definition outer_successor_args := [(0,C);(1,C);(2,C);(3,C);(4,C);(5,Succ(NVar 1)(NVar 0));(6,Out(NVar 3)(NVar 4))].
Definition outer_successor_type := close(npis outer_successor_args(Out(Cons(NVar 0)(NVar 2)(NVar 3))(Cons(NVar 1)(NVar 2)(NVar 4))))eq_refl.
Definition outer_successor := close(nlams(outer_successor_args++outer_fields)
 (napps(NVar 23)[NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;NVar 5;napps(NVar 6)[NVar 20;NVar 21;NVar 22;NVar 23]]))eq_refl.
Theorem outer_sorted : Typed ε outer(Arrow BC.carrier(Arrow BC.carrier(𝓤 10))).
Proof. RkCheck.certify_with 512. Qed.
Theorem outer_nil_typed : Typed ε outer_nil(app(app outer(BC.atom GEmpty))(BC.atom GEmpty)).
Proof. RkCheck.certify_with 1024. Qed.
Theorem outer_zero_type_sorted : Typed ε outer_zero_type(𝓤 11).
Proof. RkCheck.certify_with 512. Qed.
Theorem outer_zero_typed : Typed ε outer_zero outer_zero_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem outer_successor_type_sorted : Typed ε outer_successor_type(𝓤 11).
Proof. RkCheck.certify_with 512. Qed.
Theorem outer_successor_typed : Typed ε outer_successor outer_successor_type.
Proof. RkCheck.certify_with 2048. Qed.

End ResourceContextOperationsNative.
Print Assumptions ResourceContextOperationsNative.context_cons_typed.
Print Assumptions ResourceContextOperationsNative.append_cons_typed.
Print Assumptions ResourceContextOperationsNative.bound_positive_typed.
Print Assumptions ResourceContextOperationsNative.outer_successor_typed.
