(** Real constructor branches preserve both interface grades of a retained
    lambda. The checked child passes supply the common body grade even when
    the old body has redexes and the output has different raw syntax. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticRankedCompactRows ArithmeticRankedSubstitutionNodeData ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformSweepStructural ArithmeticUniformSweepSite ArithmeticUniformSweepNodeFrame
 ArithmeticUniformStampObservers ArithmeticLiftedPassBeta ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedLiftFresh ArithmeticTypedApplication ArithmeticTypedSort ArithmeticTypedBinders.
Module ArithmeticFusedOccurrenceCopySweepRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram
 ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticFusedOccurrenceCopySweepCode.ArithmeticFusedOccurrenceCopySweepCode.
Local Abbreviation fs:=(nat->term). Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape. Local Abbreviation dest:=ArithmeticUniformSweepNodeFrame.dest.
Local Abbreviation out:=ArithmeticUniformSweepNodeFrame.out. Local Abbreviation struct:=ArithmeticUniformSweepStructural.frame.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H) in get r].
Definition skip G p n t l u a (N:derives G (Not(lambda t))):derives G (keeps p n t l u a).
Proof. apply imp_intro,false_elim;eapply imp_elim;[apply under;exact N|apply here]. Defined.
Definition leaf G p n v s u a:derives G (keeps p n (source (Leaf v) s)(stamp(Leaf v)s) u a).
Proof. apply skip;destruct v;[apply ArithmeticTypedLiftFresh.variable_not_lambda|apply ArithmeticTypedSort.not_lambda]. Defined.
Definition beta G p n old s u a:derives G (keeps p n (source (Application old)s)(stamp(Application old)s)u a).
Proof. apply skip,ArithmeticTypedApplication.not_lambda. Defined.

Definition held G p s d x y l r h j
 (old:data G (Binder true)(pars p)s)(F:struct G p true true s d x y l r h j):
 derives G (packet p (s 1)(source (Binder true)s)(stamp (Binder true)s)
 (source (Binder true)(out true s d x y l r h j))(stamp (Binder true)(out true s d x y l r h j))).
Proof.
 pose (root:=and_left _ _ _ (ArithmeticUniformSweepStructural.prev _ _ _ _ _ _ _ _ _ _ _ _ F)).
 pose (newL:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepStructural.left _ _ _ _ _ _ _ _ _ _ _ _ F))).
 pose (newR:=and_left _ _ _ (and_left _ _ _ (ArithmeticUniformSweepStructural.right _ _ _ _ _ _ _ _ _ _ _ _ F))).
 pose (v:=fun i=>nth i [s 10;s 7;s 2;s 3;s 11;s 4;s 5;s 0;s 9;x;y;s 11;l;r;d;j] Zero).
 pose (aL:=fun i=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ i (fst old)).
 pose (aR:=fun i=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ i (snd old)).
 pose (bL:=fun i=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ i newL).
 pose (bR:=fun i=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ i newR).
 pose (top:=fun i=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ i root).
 pose (header:=ArithmeticLiftedPassBeta.bind_room G (rk p)(s 11)(s 10)(s 4)(s 5)(top 3)).
 assert (bounds:forall i,i<16->derives G (Le(v i)(rk p))).
 { intros i I;do 16 (destruct i as [|i];[unfold v;cbn [nth];first [get header|exact (aL 2)|exact (aR 2)|exact (aR 0)|exact (aR 4)|exact (aR 5)|exact (bL 2)|exact (bL 3)|exact (bR 0)|exact (bR 2)|exact (bR 3)|exact (bR 5)]|]);lia. }
 pose (q:=options p).
 pose (table:=ArithmeticOccurrenceRouteAlternatives.pack language G true q (source (Binder true)s)(stamp (Binder true)s)(s 1)
  (source (Binder true)(out true s d x y l r h j))(stamp (Binder true)(out true s d x y l r h j))v bounds).
 assert (rows:derives G (both q (source (Binder true)s)(stamp (Binder true)s)(s 1)
  (source (Binder true)(out true s d x y l r h j))(stamp (Binder true)(out true s d x y l r h j))v)).
 { apply and_intro;apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact (snd old)]|apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact newR]]. }
 eapply or_elim;[exact (table rows)|apply here|apply here].
Qed.
Definition retain G A p q d b v s u x y l r h j
 (S:site G A p q d (shape b v)s u)(F:struct G p b v s d x y l r h j):
 derives G (keeps p (s 1)(source(shape b v)s)(stamp(shape b v)s)
 (source (dest b v)(out b s d x y l r h j))(stamp (dest b v)(out b s d x y l r h j))).
Proof.
 destruct b,v.
 - apply imp_intro,under;eapply held;[exact (ArithmeticUniformSweepSite.checked S)|exact F].
 - apply skip,ArithmeticTypedBinders.product_not_lambda.
 - apply beta.
 - apply beta.
Qed.
End ArithmeticFusedOccurrenceCopySweepRows.
Print Assumptions ArithmeticFusedOccurrenceCopySweepRows.retain.
