(** Locate a decorated contraction and each later raw term in the untrimmed
    source history. The ordinary first substitution is identified from the
    source's own selected digit and the independently checked decorated copy. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticRetainedRouteSyntax
 ArithmeticLiftedPassAgreementEffects ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelPassObservation
 ArithmeticTypedSourceParallelContractum ArithmeticGuardedArgumentEndpoint ArithmeticSelectedSourceHistories ArithmeticSourceBetaLeafCases
 ArithmeticSourceApplicationObservations ArithmeticTypedSourceParallelEntries ArithmeticSuperdevelopmentSubstitutionInduction
 ArithmeticFusedSymbolicSweepErasure ArithmeticFusedSymbolicRouteErasure.
Module ArithmeticFusedSymbolicSelectedRoute.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation marked:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation tables:=ArithmeticOccurrenceRoutes.tables. Local Abbreviation prep:=ArithmeticFusedSymbolicSweepErasure.prepared.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation selected:=ArithmeticSelectedSourceHistories.seen. Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next. Local Abbreviation val:=ArithmeticTypedSourceParallelContractum.next_value.
Local Abbreviation rows:=ArithmeticNormalHistorySyntax.rows.
Definition start (p:fs) t l U e x a:=And (model (p 3)(p 2)(Succ(p 3))) (move (box p) Zero U e t l x a).
Definition located (q:fs) L n m i u:=And (Eq m n)(digitF L (Succ(q 0)) i u).
Lemma located_ren q L n m i u f:rename_formula f (located q L n m i u)=located (ren f q)(rn f L)(rn f n)(rn f m)(rn f i)(rn f u).
Proof. unfold located;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Lemma start_ren p t l U e x a f:rename_formula f (start p t l U e x a)=start (ren f p)(rn f t)(rn f l)(rn f U)(rn f e)(rn f x)(rn f a).
Proof. unfold start;cbn [rename_formula];rewrite model_rename,ArithmeticOccurrenceCopyDescent.move_ren;reflexivity. Qed.
Definition from_value G p q z n t l U e y a d m u b r L v i x
 (rt:derives G (tables p))(M:derives G (prep (marked p) q))(orig:derives G (start p t l U e y a))
 (path:derives G (live p z d Zero n y a m u b))(R:derives G (rows (q 0)(q 5)n L r))(src:derives G (val q n t U L r v x))
 (pos:derives G (Eq (Add d i)r)):derives G (located q L n m i u).
Proof.
 pose (same:=ArithmeticLiftedPassAgreementEffects.raw G (p 3)(p 2)(q 2)(q 1) U t y x (and_left _ _ _ orig)
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))) (and_left _ _ _ (and_right _ _ _ orig)) (and_left _ _ _ (and_right _ _ _ src))).
 eapply (ArithmeticFusedSymbolicRouteErasure.at_rows G p q z n y a d m u b r L i);[exact rt|exact M|exact path| |exact R|exact pos].
 eapply ArithmeticLambdaWorkerProfile.digit_value;[apply symmetry;exact same|eapply and_left;exact src].
Defined.
Theorem at_selected G p v q z n ann t l U e y a d m u b r L out i
 (rt:derives G (tables p))(M:derives G (prep (marked p)(shared v q)))(orig:derives G (start p t l U e y a))
 (path:derives G (live p z d Zero n y a m u b))(original:derives G (selected v q n ann t U r out L))(pos:derives G (Eq (Add d i)r)):
 derives G (located (shared v q)L n m i u).
Proof.
 pose (q0:=shared v q).
 pose (r0:=ArithmeticNormalHistoryTraversal.shorten G (q0 0)(q0 5)n L (Succ r) r
 (ArithmeticOrderDeductions.successor_right G r r (reflexive G r))(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (and_left _ _ _ original))).
 eapply (ArithmeticGuardedArgumentEndpoint.open_next G q0 n t U L r out);[eapply and_right;exact original|].
 intros J f x mv source;rewrite located_ren.
 pose proof (mv _ rt) as rm;unfold tables in rm;rewrite ArithmeticOccurrenceRoutes.model_ren in rm.
 pose proof (mv _ M) as mm;rewrite ArithmeticFusedSymbolicSweepErasure.prepared_ren in mm.
 pose proof (mv _ orig) as cp;rewrite start_ren in cp.
 pose proof (mv _ path) as tr;rewrite ArithmeticOccurrenceRouteLive.live_ren in tr.
 pose proof (mv _ r0) as rr;rewrite ArithmeticNormalHistorySyntax.rows_rename in rr.
 eapply (from_value J (ren f p)(ren f q0)(rn f z)(rn f n)(rn f t)(rn f l)(rn f U)(rn f e)(rn f y)(rn f a)(rn f d)(rn f m)(rn f u)(rn f b)(rn f r)(rn f L)(rn f out)(rn f i)x);
 [exact rm|exact mm|exact cp|exact tr|exact rr|exact source|exact (mv _ pos)].
Qed.
Definition branch G p v q z n t U r L:=forall l e y a d m u b i,
 derives G (start p t l U e y a)->derives G (live p z d Zero n y a m u b)->derives G (Eq (Add d i)r)->
 derives G (located (shared v q)L n m i u).
Definition from_selected G p v q z n ann t U r L out (rt:derives G (tables p))(M:derives G (prep (marked p)(shared v q)))(O:derives G (selected v q n ann t U r out L)):
 branch G p v q z n t U r L.
Proof. intros l e y a d m u b i cp path pos;exact (at_selected G p v q z n ann t l U e y a d m u b r L out i rt M cp path O pos). Defined.
Definition beta G e a b c rank len src dest call p wa wc wt wx v q j h u z route cap
 (O:ArithmeticSourceBetaLeafCases.observations G e a b c rank len src dest call p wa wc wt wx v q j h u z)
 (rt:derives G (tables route))(M:derives G (prep (marked route)(shared v q))):
 (branch G route v q cap (p 2)(wt 7)(wx 7)(p 12)j *
  branch G route v q cap (p 2)(wc 7)(wx 7)(p 12)h)%type.
Proof. destruct O as [basis guard digit frame sub cls];split;eapply from_selected;[exact rt|exact M|exact sub|exact rt|exact M|exact cls]. Defined.
Definition application G mode0 e mid stop rank depth index C p w s mode v q j h u z route cap
 (O:ArithmeticSourceApplicationObservations.observations G mode0 e mid stop rank depth index C p w s mode v q j h u z)
 (rt:derives G (tables route))(M:derives G (prep (marked route)(shared v q))):
 (branch G route v q cap (p 0)(ArithmeticTypedSourceParallelEntries.subject mode w)(w 2)(w 15)j *
  branch G route v q cap (p 0)(w 11)(w 2)(w 15)h)%type.
Proof. destruct O as [basis kids digit frame sub cls];split;eapply from_selected;[exact rt|exact M|exact sub|exact rt|exact M|exact cls]. Defined.
End ArithmeticFusedSymbolicSelectedRoute.
Print Assumptions ArithmeticFusedSymbolicSelectedRoute.beta.
Print Assumptions ArithmeticFusedSymbolicSelectedRoute.application.
