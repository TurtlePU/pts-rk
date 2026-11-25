(** The two ordinary readbacks kept by a retained binder and the two
    projected source sweeps have the same lifted operand, the same raw
    body and classifier, and the same final terms. The stored traces keep
    their own codes and the actual remaining sweep length. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRows ArithmeticFusedSymbolicPlateauReplay
 ArithmeticFusedSymbolicBinderAgreement ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticPairedBinderHistories
 ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicPlateauSweep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation replay:=ArithmeticFusedSymbolicPlateauReplay.replay.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation witness:=ArithmeticPairedBinderHistories.witness.
Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Local Ltac deep H:=first [exact H|let a:=constr:(and_left _ _ _ H) in deep a|let a:=constr:(and_right _ _ _ H) in deep a].
Definition rename_history G p n a x b y r L (source:derives G (Eq a x))(target:derives G (Eq b y))
 (h:derives G (hist (p 0)(p 5)n a b r L)):derives G (hist (p 0)(p 5)n x y r L).
Proof. unfold hist;repeat first [field h|apply and_intro|eapply ArithmeticLambdaWorkerProfile.digit_value;[first [exact source|exact target]|field h]]. Defined.
Definition raised G Q n k U body B val cls name result h j p q J f (m:mv G J f)(r:replay G Q n k U body B val cls name result h j p q):
 replay J (rename_parameters f Q)(rn f n)(rn f k)(rn f U)(rn f body)(rn f B)(rn f val)(rn f cls)(rn f name)(rn f result)(rn f h)(rn f j)(ren f p)(ren f q).
Proof.
 destruct r as [ea eb lhs rhs ch cj lf op];constructor;first [exact (m _ ea)|exact (m _ ch)|exact (m _ cj)|
 pose proof (m _ lhs) as p0;rewrite ArithmeticCapturedBinderRows.row_ren in p0;exact p0|
 pose proof (m _ rhs) as p0;rewrite ArithmeticCapturedBinderRows.row_ren in p0;exact p0|
 pose proof (m _ lf) as p0;rewrite fact_rename in p0;exact p0|
 pose proof (m _ eb) as p0;cbn [rename_formula] in p0;rewrite ArithmeticBinaryConstructors.binary_rename in p0;exact p0|
 pose proof (m _ op) as p0;cbn [rename_formula] in p0;rewrite ArithmeticBinaryConstructors.binary_rename in p0;exact p0].
Defined.
Definition aligned (a b p q left right:nat->term) n r name result:=And (Eq (a 0)(p 0))(And (Eq (b 0)(p 0))
 (And (Eq (a 2)(p 2))(And (Eq (b 2)(q 2))(And (Eq (a 3) name)(And (Eq (b 3) name)
 (And (hist (left 0)(left 5)(Succ n)(p 2) result r (a 6)) (hist (right 0)(right 5)(Succ n)(q 2)(q 6) r (b 6)))))))).
Definition align G Q W R left right n U A body B val cls name result h j r p q a b
 (mq:derives G (model (syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q))))(mr:derives G (model W R (Succ W)))
 (obs:replay G Q n Zero U body B val cls name result h j p q)(project:derives G (witness W R left right n U A body B val cls r a b)):
 derives G (aligned a b p q left right n r name result).
Proof.
 destruct obs as [da cz lhs rhs ht hc lift op]. pose (s0:=and_left _ _ _ project). pose (s1:=and_left _ _ _ (and_right _ _ _ project)).
 assert (lraw:derives G (And (Eq (a 0)(p 0))(Eq (a 2)(p 2)))).
 { eapply ArithmeticFusedSymbolicBinderAgreement.across;[exact mr|exact mq|apply and_intro;field s0|apply and_intro;[exact lift|exact (and_left _ _ _ lhs)]]. }
 assert (rraw:derives G (And (Eq (b 0)(p 0))(Eq (b 2)(q 2)))).
 { eapply ArithmeticFusedSymbolicBinderAgreement.across;[exact mr|exact mq|apply and_intro;field s1|apply and_intro;[exact lift|exact (and_left _ _ _ rhs)]]. }
 assert (eqL:derives G (Eq (lam (a 3)(a 4))(lam name result))) by (eapply transitivity;[apply symmetry;field s0|exact op]).
 assert (eqR:derives G (Eq (pi (b 3)(b 4))(pi name (q 6)))) by (eapply transitivity;[apply symmetry;field s1|exact cz]).
 unfold aligned;repeat first [field lraw|field rraw|exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eqL)|
 exact (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eqR)|
 exact (rename_history G left (Succ n)(a 2)(p 2)(a 4)result r (a 6) (and_right _ _ _ lraw)
 (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eqL) ltac:(field s0))|
 exact (rename_history G right (Succ n)(b 2)(q 2)(b 4)(q 6) r (b 6) (and_right _ _ _ rraw)
 (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eqR) ltac:(field s1))|apply and_intro].
Defined.
Definition from_source G Q src n U t T A body B val cls name result h j r L C p q X
 (mq:derives G (conditions Q))(ms:derives G (frm src))(st:derives G (Eq t (lam A body)))(sc:derives G (Eq T (pi A B)))
 (lhs:derives G (next src n t U L r val))(rhs:derives G (next src n T U C r cls))
 (keep:replay G Q n Zero U body B val cls name result h j p q)
 (use:forall J f left right a b,mv G J f->derives J (frm left)->derives J (frm right)->
 derives J (aligned a b (ren f p)(ren f q) left right (rn f n)(rn f r)(rn f name)(rn f result))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticPairedBinderHistories.project;[exact ms|exact st|exact sc|exact lhs|exact rhs|].
 intros J f left right a b m l0 r0 trace;apply (use J f left right a b m l0 r0).
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ ms) as ss;rewrite ArithmeticParallelPassObservation.frame_rename in ss.
 eapply align;[exact (original_model _ _ mm)|exact (and_left _ _ _ ss)|exact (raised _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m keep)|exact trace].
Defined.
End ArithmeticFusedSymbolicPlateauSweep.
Print Assumptions ArithmeticFusedSymbolicPlateauSweep.from_source.
