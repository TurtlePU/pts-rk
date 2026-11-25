(** Agreement for the application constructor follows from the two strict
    operand rows and the actual rank-one hereditary application. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticTypedEnvironmentSyntax ArithmeticRawReplacementProgram ArithmeticWorkerBodyZeroSyntax
 ArithmeticParallelPassObservation ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticParallelPassEffect ArithmeticParallelPassViewSyntax
 ArithmeticFusedOuterPassSyntax ArithmeticFusedOuterPassViews ArithmeticFusedOuterPassOperands ArithmeticFusedOuterPassEffect.
Module ArithmeticFusedOuterPassApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation one:=(Succ Zero).
Local Abbreviation ready:=ArithmeticFusedOuterPassViews.ready.
Local Abbreviation ap S n f u v:=(ArithmeticHereditaryFacts.fact (worker_table (checker S)) (Succ (worker_bound (checker S))) ArithmeticHereditaryProgram.Apply [one;n;f;u;v]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let s:=constr:(and_right _ _ _ h) in field s].
Definition roots S n E f u:=And (ready S) (And (earlier S (app f u)) (env S n E)).
Lemma roots_ren S n E f u h:rename_formula h (roots S n E f u)=roots (ren h S) (rn h n) (rn h E) (rn h f) (rn h u).
Proof. unfold roots,env;cbn [rename_formula];rewrite ArithmeticFusedOuterPassViews.ready_ren,earlier_ren,ArithmeticBinaryConstructors.binary_rename,
 ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Definition operands S n E f u x y F U v:=And (roots S n E f u) (And (raw S n E f x) (And (raw S n E u y)
 (And (worker S n E f F) (And (worker S n E u U) (ap S n F U v))))).
Lemma operands_ren S n E f u x y F U v h:rename_formula h (operands S n E f u x y F U v)=operands (ren h S)
 (rn h n) (rn h E) (rn h f) (rn h u) (rn h x) (rn h y) (rn h F) (rn h U) (rn h v).
Proof. unfold operands,raw,ArithmeticWorkerBodyZeroSyntax.raw,worker;cbn [rename_formula];rewrite roots_ren,!ArithmeticRawReplacementProgram.fact_rename,
 !ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition at_effect G S n E f u x y F U v z l r (h:derives G (operands S n E f u x y F U v))
 (view:derives G (ArithmeticParallelPassViewSyntax.details (pass S) ArithmeticBinaryConstructors.AppNode n x y z l r)):derives G (Eq v z).
Proof.
 pose (base:=and_left _ _ _ h). pose (m:=and_left _ _ _ base). pose (old:=and_left _ _ _ (and_right _ _ _ base)).
 pose (en:=and_right _ _ _ (and_right _ _ _ base)).
 pose (left:=prior G S (app f u) f old (ArithmeticBinaryConstructors.first_bound G TApp f u)).
 pose (right:=prior G S (app f u) u old (ArithmeticBinaryConstructors.second_bound G TApp f u)).
 pose (eqf:=use_row G S f n E x F l left en ltac:(field h) ltac:(field h) (and_left _ _ _ view)).
 pose (equ:=use_row G S u n E y U r right en ltac:(field h) ltac:(field h) (and_left _ _ _ (and_right _ _ _ view))).
 pose (mk:=and_left _ _ _ m).
 eapply (ArithmeticFusedOuterPassEffect.agree G (checker S) (pass S) n F U v z);[exact mk|field m| | |field h|].
 - eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|field h|exact en].
 - eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|field h|exact en].
 - eapply ArithmeticParallelPassEffect.transport;[apply symmetry;exact eqf|apply symmetry;exact equ|exact (and_right _ _ _ (and_right _ _ _ view))].
Defined.
Definition observed G S n E f u x y F U v z (h:derives G (operands S n E f u x y F U v))
 (o:derives G (obs S n (app x y) z)):derives G (Eq v z).
Proof.
 pose (ready0:=and_left _ _ _ (and_left _ _ _ h)).
 eapply ArithmeticParallelPassNodeAgreement.open_view;[exact (ArithmeticParallelPassNodeView.node G (pass S) ArithmeticBinaryConstructors.AppNode n x y z ltac:(field ready0) o)|].
 intros J g move l r d. pose proof (move _ h) as hh;rewrite operands_ren in hh.
 eapply (at_effect J (ren g S));[exact hh|exact d].
Defined.
Definition from_children G S n E f u x y v z (h:derives G (roots S n E f u))
 (rf:derives G (raw S n E f x)) (ru:derives G (raw S n E u y))
 (hr:derives G (worker S n E (app f u) v)) (o:derives G (obs S n (app x y) z)):derives G (Eq v z).
Proof.
 pose (m:=and_left _ _ _ h).
 eapply (ArithmeticFusedOuterPassOperands.images G (checker S) one n E f u v _ (and_left _ _ _ m) hr).
 intros J g F U move apply0 fn arg.
 pose proof (move _ h) as base;rewrite roots_ren in base.
 pose proof (move _ rf) as rawf;unfold raw,ArithmeticWorkerBodyZeroSyntax.raw in rawf;rewrite ArithmeticRawReplacementProgram.fact_rename in rawf.
 pose proof (move _ ru) as rawu;unfold raw,ArithmeticWorkerBodyZeroSyntax.raw in rawu;rewrite ArithmeticRawReplacementProgram.fact_rename in rawu.
 pose proof (move _ o) as greedy;unfold obs in greedy;rewrite ArithmeticParallelPassObservation.obs_rename,ArithmeticBinaryConstructors.binary_rename in greedy.
 eapply (observed J (ren g S) (rn g n) (rn g E) (rn g f) (rn g u) (rn g x) (rn g y) F U (rn g v) (rn g z));[|exact greedy].
 unfold operands;repeat first [exact base|exact rawf|exact rawu|exact fn|exact arg|exact apply0|apply and_intro].
Defined.
Definition agree G S n E f u x v z (m:derives G (ready S)) (ih:derives G (earlier S (app f u))) (en:derives G (env S n E))
 (r:derives G (raw S n E (app f u) x)) (h:derives G (worker S n E (app f u) v)) (o:derives G (obs S n x z)):derives G (Eq v z).
Proof.
 assert (roots0:derives G (roots S n E f u)) by (apply and_intro;[exact m|apply and_intro;assumption]).
 eapply (ArithmeticFusedOuterPassViews.raw G S ArithmeticBinaryConstructors.AppNode n E f u x _ ltac:(field m) r).
 intros J g move l r0 d point. pose proof (move _ roots0) as rr;rewrite roots_ren in rr.
 pose proof (move _ h) as op;unfold worker in op;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticBinaryConstructors.binary_rename in op.
 pose proof (move _ o) as greedy;unfold obs in greedy;rewrite ArithmeticParallelPassObservation.obs_rename in greedy.
 eapply (from_children J (ren g S) (rn g n) (rn g E) (rn g f) (rn g u) l r0 (rn g v) (rn g z));[exact rr|field point|field point|exact op|].
 eapply ArithmeticParallelPassNodeAgreement.input;[exact (and_left _ _ _ point)|exact greedy].
Defined.
End ArithmeticFusedOuterPassApplication.
Print Assumptions ArithmeticFusedOuterPassApplication.agree.
