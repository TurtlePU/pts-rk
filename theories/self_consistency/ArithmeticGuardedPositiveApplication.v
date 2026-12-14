(** A positive source history either ends with a neutral operator or has
    a genuine beta firing at an actual digit in all three source tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticNormalHistorySyntax ArithmeticBoundedDigits ArithmeticParallelPassObservation ArithmeticTypedEnvironmentSyntax
 ArithmeticSourceModelWitnesses ArithmeticApplicationHistoryCases ArithmeticGuardedApplicationLast ArithmeticGuardedUnfiredApplication.
Module ArithmeticGuardedPositiveApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticGuardedUnfiredApplication.ArithmeticGuardedUnfiredApplication.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda. Local Abbreviation app:=(binary TApp). Local Abbreviation one:=(Succ Zero).
Local Abbreviation final:=ArithmeticGuardedApplicationLast.edge.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Local Ltac lift m e law:=let H:=fresh in pose proof (m _ e) as H;rewrite law in H;exact H.
Definition right G p q s v w b (h:derives G (data p q s v))(no:forbidden G p q s v)
 (ew:derives G (final p (v 0)(v 2)w(v 8)))(eb:derives G (final q (v 0)(v 3)b(v 9))):derives G (Not(lam(v 9))).
Proof. eapply (ArithmeticGuardedApplicationLast.open_last G s (v 0)(v 7)(v 10)(v 1)(v 4));[field h|field h|].
 intros J f m a ea;unfold Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply (at_last J (ren f p)(ren f q)(ren f s)(ren f v)(rn f w)(rn f b)a);[lift m h data_ren|exact (raise _ _ _ _ _ _ _ m no)|
 lift m ew ArithmeticGuardedApplicationLast.edge_ren|lift m eb ArithmeticGuardedApplicationLast.edge_ren|exact ea].
Qed.
Definition left G p q s v w (h:derives G (data p q s v))(no:forbidden G p q s v)(ew:derives G (final p (v 0)(v 2)w(v 8))):derives G (Not(lam(v 9))).
Proof. eapply (ArithmeticGuardedApplicationLast.open_last G q (v 0)(v 6)(v 9)(v 1)(v 3));[field h|field h|].
 intros J f m b eb;unfold Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply (right J (ren f p)(ren f q)(ren f s)(ren f v)(rn f w)b);[lift m h data_ren|exact (raise _ _ _ _ _ _ _ m no)|lift m ew ArithmeticGuardedApplicationLast.edge_ren|exact eb].
Qed.
Definition neutral G p q s v (h:derives G (data p q s v))(no:forbidden G p q s v):derives G (Not(lam(v 9))).
Proof. eapply (ArithmeticGuardedApplicationLast.open_last G p (v 0)(v 5)(v 8)(v 1)(v 2));[field h|field h|].
 intros J f m w ew;unfold Not;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply (left J (ren f p)(ren f q)(ren f s)(ren f v)w);[lift m h data_ren|exact (raise _ _ _ _ _ _ _ m no)|exact ew].
Qed.
Theorem analyze G p q s n t f a u F A l H I K X (mp:derives G (frame p))(mq:derives G (frame q))(ms:derives G (frame s))
 (hw:derives G (hist (p 0)(p 5)n t u l H))(hb:derives G (hist (q 0)(q 5)n f F l I))(ha:derives G (hist (s 0)(s 5)n a A l K))
 (start:derives G (Eq t(app f a)))(positive:derives G (Le one l))(plain:derives G (Imp (Not(lam F))X))
 (hit:ArithmeticApplicationHistoryCases.exposure G p q s l H I K X):derives G X.
Proof.
 pose (v:=fun j=>nth j [n;l;H;I;K;t;f;a;u;F;A] Zero).
 assert (d:derives G (data p q s v)) by (unfold data,v;cbn [nth];repeat first [assumption|apply and_intro]).
 eapply or_elim;[apply classical|apply here|].
 eapply imp_elim;[apply under;exact plain|]. eapply (neutral _ p q s v);[apply under;exact d|].
 intros J g m k y b x e;apply (imp_elim J (rename_formula g X) Bot).
 - exact (m _ (here G (Not X))).
 - eapply (hit J g k y b x (fun Z h=>m _ (under _ _ _ h)));field e.
Qed.
End ArithmeticGuardedPositiveApplication.
Print Assumptions ArithmeticGuardedPositiveApplication.analyze.
