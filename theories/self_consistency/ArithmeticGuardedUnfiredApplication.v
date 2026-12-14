(** In the absence of a beta firing, the three independent original
    histories retain their application shape at every matching digit.
    For positive length the very last retained step certifies a neutral
    terminal head. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticInductionSyntax
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticClauseRenaming
 ArithmeticNormalHistorySyntax ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticTypedEnvironmentSyntax ArithmeticApplicationHistoryCases
 ArithmeticReadbackParallelHistorySyntax ArithmeticReadbackParallelHistories ArithmeticReadbackParallelDigits ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses
 ArithmeticGuardedApplicationLast.
Module ArithmeticGuardedUnfiredApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticReadbackParallelHistorySyntax.ArithmeticReadbackParallelHistorySyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF. Local Abbreviation app:=(binary TApp). Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation one:=(Succ Zero). Local Abbreviation final:=ArithmeticGuardedApplicationLast.edge.
Definition data (p q s v:nat->term):=And(frame p)(And(frame q)(And(frame s)(And (Le one (v 1))
 (And(hist (p 0)(p 5)(v 0)(v 5)(v 8)(v 1)(v 2))(And(hist(q 0)(q 5)(v 0)(v 6)(v 9)(v 1)(v 3))
 (And(hist(s 0)(s 5)(v 0)(v 7)(v 10)(v 1)(v 4))(Eq(v 5)(app(v 6)(v 7))))))))).
Lemma data_ren p q s v g:rename_formula g (data p q s v)=data (ren g p)(ren g q)(ren g s)(ren g v).
Proof. unfold data;cbn [rename_formula];rewrite !frame_rename,!ArithmeticNormalHistorySyntax.history_rename,binary_rename;reflexivity. Qed.
Definition event (p q s v:nat->term) k z b a:=And (Le (Succ k)(v 1))(And (digit (v 2)(Succ(p 0))k z)
 (And (digit (v 3)(Succ(q 0))k b)(And (digit (v 4)(Succ(s 0))k a)(beta p b a z)))).
Definition forbidden G p q s v:=forall J f,mv G J f->forall k z b a,derives J (event (ren f p)(ren f q)(ren f s)(ren f v)k z b a)->derives J Bot.
Definition raise G p q s v J f (m:mv G J f)(h:forbidden G p q s v):forbidden J (ren f p)(ren f q)(ren f s)(ren f v).
Proof. intros K g move k z b a e;apply (h K (fun j=>g(f j))(ArithmeticSourceStageSelection.compose _ _ _ _ _ m move) k z b a).
 eapply (eq_rect _ (derives K) e);unfold event,beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren;
 repeat rewrite rename_term_comp;reflexivity.
Defined.
Definition now G p q s v k z b a (h:forbidden G p q s v)(d:derives G (event p q s v k z b a)):derives G Bot.
Proof.
 pose (f:=fun j:nat=>j);assert (m:mv G G f) by (intros A H;unfold f;rewrite ArithmeticInductionSyntax.rename_identity;exact H).
 apply (h G f m k z b a);unfold event,beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren,f.
 repeat rewrite ArithmeticClauseRenaming.term_identity;exact d.
Defined.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition shape_at G p q s v i w b a (h:derives G (data p q s v))(no:forbidden G p q s v)(idx:derives G (Le i(v 1)))
 (dw:derives G (digit(v 2)(Succ(p 0))i w))(db:derives G (digit(v 3)(Succ(q 0))i b))(da:derives G (digit(v 4)(Succ(s 0))i a)):
 derives G (Eq w(app b a)).
Proof.
 pose (o:=ArithmeticReadbackParallelDigits.slots p q s (v 0)(v 1)(v 2)(v 3)(v 4)i w b a (v 8)(v 9)(v 10)(v 5)(v 6)(v 7)).
 eapply (ArithmeticReadbackParallelHistories.at_digit_shape G o AppNode);[intros [];field h|intros [];assumption| |exact idx|field h].
 intros J f m k old next bound ds sh steps;pose proof (m _ h) as hv;rewrite data_ren in hv.
 pose (eff:=ArithmeticApplicationHistoryCases.computed J (ren f p)(ren f q)(ren f s)(rn f(v 0))(old whole)(old left)(old right)(next whole)(next left)(next right)
 ltac:(field hv) ltac:(field hv) ltac:(field hv) sh (steps whole)(steps left)(steps right)).
 eapply or_elim;[exact eff|eapply and_right;apply here|apply false_elim].
 eapply (no _ f (fun X j=>under _ _ _ (m _ j)) k (next whole)(next left)(next right)).
 unfold event;repeat first [apply here|exact (under _ _ _ bound)|exact (under _ _ _ (ds whole))|exact (under _ _ _ (ds left))|exact (under _ _ _ (ds right))|apply and_intro].
Qed.
Theorem at_last G p q s v w b a (h:derives G (data p q s v))(no:forbidden G p q s v)
 (ew:derives G (final p (v 0)(v 2)w(v 8)))(eb:derives G (final q (v 0)(v 3)b(v 9)))(ea:derives G (final s (v 0)(v 4)a(v 10))):
 derives G (Not(lam(v 9))).
Proof.
 pose (shape0:=shape_at G p q s v one w b a h no ltac:(field h) (and_left _ _ _ ew)(and_left _ _ _ eb)(and_left _ _ _ ea)).
 pose (eff:=ArithmeticApplicationHistoryCases.computed G p q s (v 0)w b a (v 8)(v 9)(v 10) ltac:(field h) ltac:(field h) ltac:(field h)
 shape0 (and_right _ _ _ ew)(and_right _ _ _ eb)(and_right _ _ _ ea)).
 eapply or_elim;[exact eff|eapply and_left;apply here|apply false_elim].
 assert (denied:forbidden (beta p (v 9)(v 10)(v 8)::G)p q s v) by (intros J f m;exact (no J f (fun X j=>m _ (under _ _ _ j)))).
 apply (now _ p q s v Zero (v 8)(v 9)(v 10) denied);unfold event;apply and_intro;[apply under;field h|].
 repeat first [apply here|solve [apply under;eapply ArithmeticNormalHistorySyntax.initial;field h]|apply and_intro].
Qed.
End ArithmeticGuardedUnfiredApplication.
Print Assumptions ArithmeticGuardedUnfiredApplication.at_last.
