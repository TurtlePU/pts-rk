(** A computed application can expose a lambda during the first sweep.
    When both operand computations already succeed at rank one, their
    actual values select the effect. A rank-two Apply consumes the result
    of that sweep and the full remaining original history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyZeroSyntax ArithmeticRawReplacementProgram ArithmeticLambdaWorkerProfile
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassEffect ArithmeticFusedOuterPassSyntax ArithmeticFusedOuterPassViews
 ArithmeticFusedOuterPassInduction ArithmeticGuardedSweepRemainder ArithmeticGuardedRankTwoEffect ArithmeticWorkerGradeAgreement ArithmeticFusedOuterPassOperands.
Module ArithmeticGuardedRankTwoApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedOuterPassSyntax.ArithmeticFusedOuterPassSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation ready:=ArithmeticFusedOuterPassViews.ready. Local Abbreviation app:=(binary TApp).
Local Abbreviation AP:=ArithmeticHereditaryProgram.Apply. Local Abbreviation two:=(Succ(Succ Zero)). Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation apply2 S n F U v:=(ArithmeticHereditaryFacts.fact (worker_table (checker S))(Succ(worker_bound (checker S))) AP [two;n;F;U;v]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition inputs S n E f u F U v:=And (ready S)(And (env S n E)(And (worker S n E f F)(And (worker S n E u U)(apply2 S n F U v)))).
Lemma inputs_ren S n E f u F U v g:rename_formula g (inputs S n E f u F U v)=inputs (ren g S)(rn g n)(rn g E)(rn g f)(rn g u)(rn g F)(rn g U)(rn g v).
Proof. unfold inputs,env,worker;cbn [rename_formula];rewrite ArithmeticFusedOuterPassViews.ready_ren,ArithmeticHereditaryNormalSyntax.environment_rename,
 !ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition suffix S n x z k:=prefix (size0 S)(pass_table S)n x z k.
Lemma suffix_ren S n x z k g:rename_formula g (suffix S n x z k)=suffix (ren g S)(rn g n)(rn g x)(rn g z)(rn g k).
Proof. apply ArithmeticLambdaWorkerProfile.prefix_rename. Qed.
Definition develop G S n E f u x y F U v a b h z k (i:derives G (inputs S n E f u F U v))
 (rf:derives G (raw S n E f x))(ru:derives G (raw S n E u y))(d:derives G (ArithmeticParallelPassViewSyntax.details (pass S) ArithmeticBinaryConstructors.AppNode n x y h a b))
 (tail0:derives G (suffix S n h z (Succ k))):derives G (Eq z v).
Proof.
 pose (m:=and_left _ _ _ i). pose (mk:=and_left _ _ _ m);pose (mr:=and_left _ _ _ (and_right _ _ _ m));pose (mp:=and_right _ _ _ (and_right _ _ _ m)).
 pose (en:=and_left _ _ _ (and_right _ _ _ i)). pose (rw:=and_right _ _ _ (and_right _ _ _ i)).
 pose (wf:=and_left _ _ _ rw);pose (wu:=and_left _ _ _ (and_right _ _ _ rw)).
 pose (eq1:=ArithmeticFusedOuterPassInduction.agree G (checker S)(raw_table S)(pass S)n E f x F a mk mr mp en rf wf (and_left _ _ _ d)).
 pose (eq2:=ArithmeticFusedOuterPassInduction.agree G (checker S)(raw_table S)(pass S)n E u y U b mk mr mp en ru wu (and_left _ _ _ (and_right _ _ _ d))).
 eapply (ArithmeticGuardedRankTwoEffect.conclude G (checker S)(pass S)n F U v h z (Succ k) k);
 [exact mk|exact mp|eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|exact wf|exact en]|eapply ArithmeticHereditaryNormal.replace_normal;[exact mk|exact wu|exact en]|
 field rw|eapply ArithmeticParallelPassEffect.transport;[apply symmetry;exact eq1|apply symmetry;exact eq2|exact (and_right _ _ _ (and_right _ _ _ d))]|apply eq_reflexivity|exact tail0].
Defined.
Local Ltac moved_raw move src name:=pose proof (move _ src) as name;unfold raw,ArithmeticWorkerBodyZeroSyntax.raw in name;rewrite ArithmeticRawReplacementProgram.fact_rename in name.
Definition operands G S n E f u x y F U v a h z k (i:derives G (inputs S n E f u F U v))(rf:derives G (raw S n E f x))(ru:derives G (raw S n E u y))
 (shape:derives G (Eq a (app x y)))(pass0:derives G (obs S n a h))(tail0:derives G (suffix S n h z (Succ k))):derives G (Eq z v).
Proof.
 eapply (ArithmeticFusedOuterPassViews.greedy G S ArithmeticBinaryConstructors.AppNode n a x y h);[field (and_left _ _ _ i)|exact shape|exact pass0|].
 intros J g move l r view. pose proof (move _ i) as i1;rewrite inputs_ren in i1. pose proof (move _ tail0) as t1;rewrite suffix_ren in t1.
 moved_raw move rf rf1;moved_raw move ru ru1. eapply (develop J (ren g S));[exact i1|exact rf1|exact ru1|exact view|exact t1].
Defined.
Definition after_pass G S n E f u F U v x h z k (i:derives G (inputs S n E f u F U v))(root:derives G (raw S n E (app f u)x))
 (pass0:derives G (obs S n x h))(tail0:derives G (suffix S n h z (Succ k))):derives G (Eq z v).
Proof.
 eapply (ArithmeticFusedOuterPassViews.raw G S ArithmeticBinaryConstructors.AppNode n E f u x _ ltac:(field (and_left _ _ _ i)) root).
 intros J g move l r cursor view. pose proof (move _ i) as i1;rewrite inputs_ren in i1. pose proof (move _ tail0) as t1;rewrite suffix_ren in t1.
 pose proof (move _ pass0) as edge;unfold obs in edge;rewrite ArithmeticParallelPassObservation.obs_rename in edge.
 eapply (operands J (ren g S));[exact i1|field view|field view|exact (and_left _ _ _ view)|exact edge|exact t1].
Defined.
Definition history G S n E f u F U v x z k (i:derives G (inputs S n E f u F U v))(root:derives G (raw S n E (app f u)x))
 (h:derives G (suffix S n x z (Succ(Succ k)))):derives G (Eq z v).
Proof.
 eapply (ArithmeticGuardedSweepRemainder.from_prefix G (pass S)n x z (Succ(Succ k))(Succ k));[apply eq_reflexivity|exact h|].
 intros J g move y edge rest. pose proof (move _ i) as i1;rewrite inputs_ren in i1. moved_raw move root r1;cbn [map] in r1;rewrite ArithmeticBinaryConstructors.binary_rename in r1.
 eapply (after_pass J (ren g S));[exact i1|exact r1|apply or_right;exact edge|exact rest].
Defined.
End ArithmeticGuardedRankTwoApplication.
Print Assumptions ArithmeticGuardedRankTwoApplication.history.
