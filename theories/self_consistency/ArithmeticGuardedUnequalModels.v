(** Models and terminal cases for two independently normalizing greedy
    histories connected by a single superdevelopment. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticBoundedDigitSubstitution
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalReductionRigidity ArithmeticGuardedSweepAbsorption ArithmeticParallelHistoryInvariant ArithmeticParallelHistoryInvariantSyntax ArithmeticGuardedUnequalClock
 ArithmeticGuardedUnequalRows ArithmeticGuardedNormalSuffix ArithmeticGuardedHistoryScope ArithmeticGuardedHistoryComparison ArithmeticTypedSourceSuperMonotonicity ArithmeticProjectedRawInput
 ArithmeticWorkerBodyParallelProgram ArithmeticFactTransport ArithmeticSuperdevelopment ArithmeticCallBounds.
Module ArithmeticGuardedUnequalModels.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticGuardedUnequalClock.ArithmeticGuardedUnequalClock.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation supplied:=ArithmeticGuardedHistoryComparison.supplied.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Definition lp(p:nat->term)i:=nth i [p 0;p 16;p 17;p 18;p 19;p 1;p 28;p 29] Zero.
Definition rp(p:nat->term)i:=nth i [p 5;p 20;p 21;p 22;p 23;p 6;p 30;p 31] Zero.
Definition left_hist (p:nat->term):=hist(p 0)(p 1)(p 10)(p 24)(p 4)(p 2)(p 3).
Definition right_hist(p:nat->term):=hist(p 5)(p 6)(p 10)(p 25)(p 9)(p 7)(p 8).
Definition funds(p:nat->term):=supplied(lp p)(p 10)(p 24)(p 14)(p 15)(p 11)(p 13)(p 12)(p 26)(p 27).
Record support G p:=Support {
 lnormal:parameters; rnormal:parameters; lm:derives G(conditions lnormal);rm:derives G(conditions rnormal);
 lu:derives G(nf lnormal(p 10)(p 4));rv:derives G(nf rnormal(p 10)(p 9));
 lf:derives G(frame(lp p));rf:derives G(frame(rp p));lh:derives G(left_hist p);rh:derives G(right_hist p);paid:derives G(funds p) }.
Definition moved G p J f (m:mv G J f)(s:support G p):support J(ren f p).
Proof. destruct s as [N O l r u v lp0 rp0 hl hr money]. refine (Support _ _ (rename_parameters f N)(rename_parameters f O) _ _ _ _ _ _ _ _ _);
 first [rewrite <-conditions_rename;apply m;assumption|pose proof(m _ u)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z|
 pose proof(m _ v)as z;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in z;exact z|
 pose proof(m _ lp0)as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact z|pose proof(m _ rp0)as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;exact z|
 pose proof(m _ hl)as z;unfold left_hist in z;rewrite ArithmeticNormalHistorySyntax.history_rename in z;exact z|pose proof(m _ hr)as z;unfold right_hist in z;rewrite ArithmeticNormalHistorySyntax.history_rename in z;exact z|
 pose proof(m _ money)as z;unfold funds in z;rewrite ArithmeticGuardedHistoryComparison.supplied_ren in z;exact z].
Qed.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let b:=constr:(and_right _ _ _ h) in field b].
Definition scoped G p j a (s:support G p)(idx:derives G(Le j(p 2)))(digit:derives G(D p j a)):
 derives G(ArithmeticCheckerFacts.fact(p 13)(Succ(p 11)) Scope [p 10;a]).
Proof. pose (fund:=paid _ _ s);eapply (ArithmeticGuardedHistoryScope.at_digit _ (lp p));[exact(lf _ _ s)|field fund|field fund|field fund|exact(lh _ _ s)|exact idx|exact digit]. Qed.
Definition together G p i j a b x y (s:support G p)(v:derives G(inputs p (Succ i)(Succ j)a b))
 (l:derives G(pass(p 0)(p 1)(p 10)a x))(r:derives G(pass(p 5)(p 6)(p 10)b y)):derives G(edge p x y).
Proof.
 pose (fund:=paid _ _ s);pose (d:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v))).
 pose (scope0:=scoped G p (Succ i)a s (and_left _ _ _ v)d).
 eapply (ArithmeticTypedSourceSuperMonotonicity.monotone G (p 14)(p 15)(lp p)(rp p)(p 11)(p 11)(p 13)(p 12)(p 11)(p 11)(p 13)(p 12)(p 26)(p 27)(p 11)(p 13)(p 10)a b x y);
 try first [field fund|exact(lf _ _ s)|exact(rf _ _ s)|exact scope0|do 4 eapply and_right;exact v|apply or_right;exact l|apply or_right;exact r].
 eapply transitive with (t:=Add (p 10)(Exp(Succ(p 0))));[apply ArithmeticAdditionOrder.monotone;[apply reflexive|eapply ArithmeticNormalHistoryNodeSyntax.digit_range;exact d]|field fund].
Qed.
Definition left_end G p (s:support G p):zero_case G p.
Proof.
 intros j a b v;pose (da:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v)));pose (db:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v)))).
 pose (eq0:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ da (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (lh _ _ s))).
 pose (fund:=paid _ _ s).
 assert (eb:derives G(edge p(p 4)b)) by (eapply ArithmeticFactTransport.transport;[|do 4 eapply and_right;exact v];repeat split;first [apply eq_reflexivity|exact eq0]).
 assert (eqb:derives G(Eq(p 4)b)).
 { eapply (ArithmeticNormalReductionRigidity.normal_fixed G ArithmeticNormalReductionRigidity.Single (p 11)(p 13)(Succ(p 11)) Zero Zero _ _ _ _ _ (p 12));[exact(normal_model _ _ (lm _ _ s))|field fund|exact eb|apply or_left;exact(lu _ _ s)]. }
 apply symmetry;eapply (ArithmeticGuardedNormalSuffix.pin G _ (rp p));[exact(lm _ _ s)|exact(rf _ _ s)|exact(lu _ _ s)|exact(rh _ _ s)|eapply and_left;eapply and_right;exact v|exact db|apply symmetry;exact eqb].
Qed.
Definition right_end G p i a b (s:support G p)(v:derives G(inputs p (Succ i)Zero a b)):derives G(answer p).
Proof.
 pose (fund:=paid _ _ s);pose (idx:=and_left _ _ _ v);pose (da:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ v))).
 pose (db:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ v)))).
 pose (eb:=ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ db (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ (rh _ _ s))).
 assert (dev0:derives G(edge p a(p 9))) by (eapply ArithmeticFactTransport.transport;[|do 4 eapply and_right;exact v];repeat split;first [apply eq_reflexivity|exact eb]).
 pose (st:=scoped G p (Succ i)a s idx da).
 eapply (ArithmeticParallelHistoryInvariant.open_previous G (ArithmeticGuardedUnequalRows.left p)i a);[exact idx|exact(ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ (lh _ _ s))|exact da|].
 intros J f m x dx sx;pose (q:=ren f p);pose (s1:=moved _ _ _ _ m s);pose (fund1:=paid _ _ s1).
 pose proof(m _ dev0)as e;unfold edge in e;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in e.
 pose proof(m _ st)as sc1;rewrite ArithmeticCheckerFacts.fact_rename in sc1.
 assert (scopea:sc J (q 10)(rn f a)) by (exists(q 11),(q 13);split;[field fund1|exact sc1]).
 pose (eqx:=ArithmeticGuardedSweepAbsorption.one J _ (lp q)(q 11)(q 11)(q 13)(q 12)(q 10)(rn f a)(q 9)x (rm _ _ s1) ltac:(field fund1) ltac:(field fund1) (lf _ _ s1) scopea e (or_right _ _ _ sx) (rv _ _ s1)).
 eapply (ArithmeticGuardedNormalSuffix.pin J _ (lp q));[exact(rm _ _ s1)|exact(lf _ _ s1)|exact(rv _ _ s1)|exact(lh _ _ s1)|apply ArithmeticCallBounds.forget_successor;exact(m _ idx)|exact dx|apply symmetry;exact eqx].
Qed.
End ArithmeticGuardedUnequalModels.
Print Assumptions ArithmeticGuardedUnequalModels.together.
Print Assumptions ArithmeticGuardedUnequalModels.right_end.
