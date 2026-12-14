(** Independent numerical resource order. Raw order transports predicates
    along the existing literal successor graph; no tower, source checker or
    normalization property is among its clauses. Negative guarded order
    retains both number witnesses for use in a negative consumer. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import BranchingCarrier ResourceSourceLiftBinary
 SortedLambdaCheck.
Import ListNotations.
Module PositiveNormalizationNativeTowerOrder.
Import CommonCodes Core ResourceSourceLiftBinary.ResourceSourceLiftBinary.
Definition bottom:=NClosed Bottom.
Definition upward:=npis[(20,C);(21,C);(22,Succ(NVar 20)(NVar 21));
 (23,NApp(NVar 10)(NVar 20))](NApp(NVar 10)(NVar 21)).
Definition order_fields:=[(10,nArrow C(NSort 4));(11,upward)].
Definition order:=close(nlams[(0,C);(1,C)](npis order_fields
 (nArrow(NApp(NVar 10)(NVar 0))(NApp(NVar 10)(NVar 1)))))eq_refl.
Definition Le x y:=napps(NClosed order)[x;y].
Definition order_type:=close(nArrow C(nArrow C(NSort 10)))eq_refl.
Theorem order_sorted:Typed ε order order_type.
Proof. RkCheck.certify_with 2048. Qed.
Definition refl_type:=close(NPi 0 C(Le(NVar 0)(NVar 0)))eq_refl.
Definition refl:=close(nlams([(0,C)]++order_fields++[(12,NApp(NVar 10)(NVar 0))])
 (NVar 12))eq_refl.
Definition step_type:=close(npis[(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))]
 (Le(NVar 0)(NVar 1)))eq_refl.
Definition step:=close(nlams([(0,C);(1,C);(2,Succ(NVar 0)(NVar 1))]++
 order_fields++[(12,NApp(NVar 10)(NVar 0))])
 (napps(NVar 11)[NVar 0;NVar 1;NVar 2;NVar 12]))eq_refl.
Definition trans_type:=close(npis[(0,C);(1,C);(2,C);(3,Le(NVar 0)(NVar 1));
 (4,Le(NVar 1)(NVar 2))](Le(NVar 0)(NVar 2)))eq_refl.
Definition trans:=close(nlams([(0,C);(1,C);(2,C);(3,Le(NVar 0)(NVar 1));
 (4,Le(NVar 1)(NVar 2))]++order_fields++[(12,NApp(NVar 10)(NVar 0))])
 (napps(NVar 4)[NVar 10;NVar 11;napps(NVar 3)[NVar 10;NVar 11;NVar 12]]))eq_refl.
Theorem refl_typed:Typed ε refl refl_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem step_typed:Typed ε step step_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem trans_typed:Typed ε trans trans_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition numeric_fields x y:=[(30,Num x);(31,Num y);(32,Le x y)].
Definition numeric:=close(nlams[(0,C);(1,C)]
 (nArrow(npis(numeric_fields(NVar 0)(NVar 1))bottom)bottom))eq_refl.
Definition NLe x y:=napps(NClosed numeric)[x;y].
Definition numeric_type:=close(nArrow C(nArrow C(NSort 12)))eq_refl.
Definition numeric_intro_type:=close(npis([(0,C);(1,C)]++numeric_fields(NVar 0)(NVar 1))
 (NLe(NVar 0)(NVar 1)))eq_refl.
Definition numeric_intro:=close(nlams([(0,C);(1,C)]++numeric_fields(NVar 0)(NVar 1)++
 [(33,npis(numeric_fields(NVar 0)(NVar 1))bottom)])
 (napps(NVar 33)[NVar 30;NVar 31;NVar 32]))eq_refl.
Definition numeric_trans_type:=close(npis[(0,C);(1,C);(2,C);(3,NLe(NVar 0)(NVar 1));
 (4,NLe(NVar 1)(NVar 2))](NLe(NVar 0)(NVar 2)))eq_refl.
Definition numeric_trans:=close(nlams[(0,C);(1,C);(2,C);(3,NLe(NVar 0)(NVar 1));
 (4,NLe(NVar 1)(NVar 2));(33,npis(numeric_fields(NVar 0)(NVar 2))bottom)]
 (NApp(NVar 3)(nlams(numeric_fields(NVar 0)(NVar 1))
 (NApp(NVar 4)(nlams[(40,Num(NVar 1));(41,Num(NVar 2));(42,Le(NVar 1)(NVar 2))]
 (napps(NVar 33)[NVar 30;NVar 41;
 napps(NClosed trans)[NVar 0;NVar 1;NVar 2;NVar 32;NVar 42]]))))))eq_refl.
Theorem numeric_sorted:Typed ε numeric numeric_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem numeric_intro_typed:Typed ε numeric_intro numeric_intro_type.
Proof. RkCheck.certify_with 8192. Qed.
Theorem numeric_trans_type_sorted:Typed ε numeric_trans_type(𝓤 13).
Proof. RkCheck.certify_with 8192. Qed.
Theorem numeric_trans_typed:Typed ε numeric_trans numeric_trans_type.
Proof.
 apply(SortedLambdaCheck.SortedLambdaCheck.check_head_lambdas_sound
  16384 numeric_trans ε numeric_trans_type 13);
 [constructor|exact numeric_trans_type_sorted|vm_compute;reflexivity].
Qed.

(** The cap is exactly 2*h+1, so p<=cap expresses floor(p/2)<=h.
    Zero has a separate constructor; positive heights use the existing
    literal binary odd constructor and its independently defined Pos guard. *)
Definition ceiling_case:=npis[(20,C);(21,Pos(NVar 20))]
 (napps(NVar 700)[NVar 20;Bit false(NVar 20)]).
Definition ceiling_fields:=[(700,nArrow C(nArrow C(NSort 6)));
 (701,napps(NVar 700)[Zero;One]);(702,ceiling_case)].
Definition ceiling:=close(nlams[(0,C);(1,C)]
 (npis ceiling_fields(napps(NVar 700)[NVar 0;NVar 1])))eq_refl.
Definition Cap h c:=napps(NClosed ceiling)[h;c].
Definition ceiling_type:=close(nArrow C(nArrow C(NSort 8)))eq_refl.
Definition ceiling_zero:=close(nlams ceiling_fields(NVar 701))eq_refl.
Definition ceiling_positive_type:=close(npis[(0,C);(1,Pos(NVar 0))]
 (Cap(NVar 0)(Bit false(NVar 0))))eq_refl.
Definition ceiling_positive:=close(nlams([(0,C);(1,Pos(NVar 0))]++ceiling_fields)
 (napps(NVar 702)[NVar 0;NVar 1]))eq_refl.
Theorem ceiling_sorted:Typed ε ceiling ceiling_type.
Proof. RkCheck.certify_with 1024. Qed.
Theorem ceiling_zero_typed:Typed ε ceiling_zero(close(Cap Zero One)eq_refl).
Proof. RkCheck.certify_with 2048. Qed.
Theorem ceiling_positive_typed:Typed ε ceiling_positive ceiling_positive_type.
Proof. RkCheck.certify_with 2048. Qed.
End PositiveNormalizationNativeTowerOrder.
Print Assumptions PositiveNormalizationNativeTowerOrder.order_sorted.
Print Assumptions PositiveNormalizationNativeTowerOrder.refl_typed.
Print Assumptions PositiveNormalizationNativeTowerOrder.step_typed.
Print Assumptions PositiveNormalizationNativeTowerOrder.trans_typed.
Print Assumptions PositiveNormalizationNativeTowerOrder.numeric_sorted.
Print Assumptions PositiveNormalizationNativeTowerOrder.numeric_intro_typed.
Print Assumptions PositiveNormalizationNativeTowerOrder.numeric_trans_typed.
Print Assumptions PositiveNormalizationNativeTowerOrder.ceiling_sorted.
Print Assumptions PositiveNormalizationNativeTowerOrder.ceiling_zero_typed.
Print Assumptions PositiveNormalizationNativeTowerOrder.ceiling_positive_typed.
