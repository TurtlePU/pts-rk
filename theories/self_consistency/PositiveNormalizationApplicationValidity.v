(** Three canonical Boolean answers and two-premise truth preservation,
    sharing one Boolean algebra. The exact fibre rank stays U4. These are
    the application invariant and its actual constructor/return methods;
    no output guard or output truth is an assumption of those methods. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck.
From PTSrk.SelfConsistency Require Import GuardedTables BranchingCarrier
 BranchingCarrierValidity PositiveNormalizationGuardedPreservation.
Import ListNotations.
Module PositiveNormalizationApplicationValidity.
Import CommonCodes Core.
Definition B:=NClosed GuardedTables.GuardedTables.boolean.
Definition Can b:=GuardedTables.GuardedTables.Can 2 b.
Definition Holds b:=BranchingCarrier.BranchingCarrier.Holds b.
Definition And a b:=BranchingCarrierValidity.BranchingCarrierValidity.And a b.
Definition Map a b e:=nArrow(Holds a)(nArrow(Holds b)(Holds e)).
Definition endpoints:=[(0,B);(1,B);(2,B)].
Definition open_witnesses a b e:=[(12,NApp(NVar 40)a);(13,NApp(NVar 40)b);
 (14,NApp(NVar 40)e);(15,Map a b e)].
Definition algebra a b e:=PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.can_algebra++[(10,NSort 2);(11,npis(open_witnesses a b e)(NVar 10))].
Definition package_type:=close(npis endpoints(NSort 4))eq_refl.
Definition package:=close(nlams endpoints(npis(algebra(NVar 0)(NVar 1)(NVar 2))(NVar 10)))eq_refl.
Definition AP a b e:=napps(NClosed package)[a;b;e].
Theorem package_sorted:Typed ε package package_type.
Proof. RkCheck.certify_with 512. Qed.
Definition witnesses a b e:=[(12,Can a);(13,Can b);(14,Can e);(15,Map a b e)].
Definition intro_type:=close(npis(endpoints++witnesses(NVar 0)(NVar 1)(NVar 2))
 (AP(NVar 0)(NVar 1)(NVar 2)))eq_refl.
Definition intro:=close(nlams(endpoints++witnesses(NVar 0)(NVar 1)(NVar 2)++
 algebra(NVar 0)(NVar 1)(NVar 2))
 (napps(NVar 11)[napps(NVar 12)(map NVar[40;41;42]);
 napps(NVar 13)(map NVar[40;41;42]);napps(NVar 14)(map NVar[40;41;42]);NVar 15]))eq_refl.
Theorem intro_typed:Typed ε intro intro_type.
Proof. RkCheck.certify_with 1024. Qed.
Inductive endpoint:=function_input|argument_input|output.
Definition position e:=match e with function_input=>0|argument_input=>1|output=>2 end.
Definition inputs:=endpoints++[(3,AP(NVar 0)(NVar 1)(NVar 2))].
Definition guard_type e:=close(npis inputs(Can(NVar(position e))))(ltac:(destruct e;reflexivity)).
Definition guard e:=close(nlams(inputs++PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.can_algebra)
 (napps(NVar 3)[NVar 40;NVar 41;NVar 42;NApp(NVar 40)(NVar(position e));
 nlams(open_witnesses(NVar 0)(NVar 1)(NVar 2))(NVar(12+position e))]))(ltac:(destruct e;reflexivity)).
Theorem guard_typed e:Typed ε(guard e)(guard_type e).
Proof. destruct e;RkCheck.certify_with 1024. Qed.
Definition preservation_type:=close(npis inputs(Map(NVar 0)(NVar 1)(NVar 2)))eq_refl.
Definition preservation:=close(nlams inputs(napps(NVar 3)
 [NLam 40 B(NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.unit2);NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.star2;NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.star2;
 Map(NVar 0)(NVar 1)(NVar 2);
 nlams[(12,NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.unit2);(13,NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.unit2);(14,NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.unit2);
 (15,Map(NVar 0)(NVar 1)(NVar 2))](NVar 15)]))eq_refl.
Theorem preservation_typed:Typed ε preservation preservation_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition CanAnd a ga b gb:=napps(NClosed BranchingCarrierValidity.BranchingCarrierValidity.and_guard)[a;ga;b;gb].
Definition TruthAnd a ga b gb ha hb:=napps(NClosed BranchingCarrierValidity.BranchingCarrierValidity.intro)[a;ga;b;gb;ha;hb].
Definition TruthPart left a ga b gb h:=napps(NClosed(BranchingCarrierValidity.BranchingCarrierValidity.elim left))[a;ga;b;gb;h].
Definition Guard e a b c p:=napps(NClosed(guard e))[a;b;c;p].
Definition Preserve a b c p ha hb:=napps(NClosed preservation)[a;b;c;p;ha;hb].
Definition Source c e p:=napps(NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.source_guard)[c;e;p].
Definition Target c e p:=napps(NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.target_guard)[c;e;p].
Definition Transport c e p h:=napps(NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.preservation)[c;e;p;h].

Definition atomic_args:=[(0,B);(1,B);(2,Can(NVar 0));(3,Can(NVar 1))].
Definition atomic_type:=close(npis atomic_args(AP(NVar 0)(NVar 1)(And(NVar 0)(NVar 1))))eq_refl.
Definition atomic:=close(nlams atomic_args(napps(NClosed intro)
 [NVar 0;NVar 1;And(NVar 0)(NVar 1);NVar 2;NVar 3;CanAnd(NVar 0)(NVar 2)(NVar 1)(NVar 3);
 nlams[(20,Holds(NVar 0));(21,Holds(NVar 1))]
 (TruthAnd(NVar 0)(NVar 2)(NVar 1)(NVar 3)(NVar 20)(NVar 21))]))eq_refl.
Theorem atomic_typed:Typed ε atomic atomic_type.
Proof. RkCheck.certify_with 2048. Qed.
Definition selected_args:=[(0,B);(1,B);(2,B);(3,B);
 (4,PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.GP(NVar 0)(NVar 1));(5,PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.GP(NVar 0)(NVar 2));(6,AP(NVar 1)(NVar 2)(NVar 3))].
Definition selected_type:=close(npis selected_args(PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.GP(NVar 0)(NVar 3)))eq_refl.
Definition selected:=close(nlams selected_args(napps(NClosed PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.intro)
 [NVar 0;NVar 3;Source(NVar 0)(NVar 1)(NVar 4);Guard output(NVar 1)(NVar 2)(NVar 3)(NVar 6);
 NLam 20(Holds(NVar 0))(Preserve(NVar 1)(NVar 2)(NVar 3)(NVar 6)
 (Transport(NVar 0)(NVar 1)(NVar 4)(NVar 20))(Transport(NVar 0)(NVar 2)(NVar 5)(NVar 20)))]))eq_refl.
Theorem selected_type_sorted:Typed ε selected_type(𝓤 5).
Proof. RkCheck.certify_with 2048. Qed.
Theorem selected_typed:Typed ε selected selected_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition lambda_args:=[(0,B);(1,B);(2,B);(3,Can(NVar 0));(4,PositiveNormalizationGuardedPreservation.PositiveNormalizationGuardedPreservation.GP(NVar 1)(NVar 2))].
Definition can_u:=Source(NVar 1)(NVar 2)(NVar 4).
Definition can_e:=Target(NVar 1)(NVar 2)(NVar 4).
Definition can_t:=NClosed(GuardedTables.GuardedTables.canonical 2 true).
Definition ann_true:=And(NVar 0)GuardedTables.GuardedTables.T.
Definition au:=And(NVar 0)(NVar 1).
Definition can_at:=CanAnd(NVar 0)(NVar 3)GuardedTables.GuardedTables.T can_t.
Definition can_au:=CanAnd(NVar 0)(NVar 3)(NVar 1)can_u.
Definition lambda_type:=close(npis lambda_args(AP ann_true(NVar 1)(And au(NVar 2))))eq_refl.
Definition lambda_return:=close(nlams lambda_args(napps(NClosed intro)
 [ann_true;NVar 1;And au(NVar 2);can_at;can_u;CanAnd au can_au(NVar 2)can_e;
 nlams[(20,Holds ann_true);(21,Holds(NVar 1))]
 (TruthAnd au can_au(NVar 2)can_e
 (TruthAnd(NVar 0)(NVar 3)(NVar 1)can_u
 (TruthPart true(NVar 0)(NVar 3)GuardedTables.GuardedTables.T can_t(NVar 20))(NVar 21))
 (Transport(NVar 1)(NVar 2)(NVar 4)(NVar 21)))]))eq_refl.
Theorem lambda_type_sorted:Typed ε lambda_type(𝓤 5).
Proof. RkCheck.certify_with 2048. Qed.
Theorem lambda_return_typed:Typed ε lambda_return lambda_type.
Proof. RkCheck.certify_with 8192. Qed.

Definition expand_args:=[(0,B);(1,B);(2,B);(3,B);(4,Can(NVar 0));(5,AP(NVar 1)(NVar 2)(NVar 3))].
Definition can_q:=Guard function_input(NVar 1)(NVar 2)(NVar 3)(NVar 5).
Definition can_arg:=Guard argument_input(NVar 1)(NVar 2)(NVar 3)(NVar 5).
Definition can_result:=Guard output(NVar 1)(NVar 2)(NVar 3)(NVar 5).
Definition wq:=And(NVar 0)(NVar 1).
Definition we:=And(NVar 0)(NVar 3).
Definition expand_type:=close(npis expand_args(AP wq(NVar 2)we))eq_refl.
Definition expand_return:=close(nlams expand_args(napps(NClosed intro)
 [wq;NVar 2;we;CanAnd(NVar 0)(NVar 4)(NVar 1)can_q;can_arg;
 CanAnd(NVar 0)(NVar 4)(NVar 3)can_result;
 nlams[(20,Holds wq);(21,Holds(NVar 2))]
 (TruthAnd(NVar 0)(NVar 4)(NVar 3)can_result
 (TruthPart true(NVar 0)(NVar 4)(NVar 1)can_q(NVar 20))
 (Preserve(NVar 1)(NVar 2)(NVar 3)(NVar 5)
 (TruthPart false(NVar 0)(NVar 4)(NVar 1)can_q(NVar 20))(NVar 21)))]))eq_refl.
Theorem expand_type_sorted:Typed ε expand_type(𝓤 5).
Proof. RkCheck.certify_with 2048. Qed.
Theorem expand_return_typed:Typed ε expand_return expand_type.
Proof. RkCheck.certify_with 8192. Qed.
End PositiveNormalizationApplicationValidity.
Print Assumptions PositiveNormalizationApplicationValidity.package_sorted.
Print Assumptions PositiveNormalizationApplicationValidity.intro_typed.
Print Assumptions PositiveNormalizationApplicationValidity.guard_typed.
Print Assumptions PositiveNormalizationApplicationValidity.preservation_typed.
Print Assumptions PositiveNormalizationApplicationValidity.atomic_typed.
Print Assumptions PositiveNormalizationApplicationValidity.selected_typed.
Print Assumptions PositiveNormalizationApplicationValidity.lambda_return_typed.
Print Assumptions PositiveNormalizationApplicationValidity.expand_return_typed.
