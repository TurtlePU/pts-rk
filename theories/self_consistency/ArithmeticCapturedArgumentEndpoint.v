(** If an earlier contraction returns its argument, its entire remaining
    greedy history agrees with that of the argument in its own observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalHistorySyntax
 ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassEffect ArithmeticParallelHistoryLockstep
 ArithmeticTypedSourceParallelContractum ArithmeticSelectedSubstitutionLeaves ArithmeticApplicationResidualCases ArithmeticSourceModelWitnesses
 ArithmeticHereditaryNormalSetup ArithmeticSourceTypedEndpoint ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax.
Module ArithmeticCapturedArgumentEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar).
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Local Abbreviation capture:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Definition open_path G p n t u r X (H:derives G (pre (p 0)(p 5) n t u r))
 (k:forall J f K,ext G J f->derives J (hist (rn f (p 0))(rn f (p 5))(rn f n)(rn f t)(rn f u)(rn f r) K)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;eapply (k _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here].
Qed.
Definition paired G p q n t a u w k (P:derives G (frame p))(Q:derives G (frame q))(E:derives G (Eq t a))
 (H:derives G (pre (p 0)(p 5) n t u k))(J:derives G (pre (q 0)(q 5) n a w k)):derives G (Eq u w).
Proof.
 eapply (open_path G p n t u k);[exact H|];intros K f T m h;cbn [rename_formula].
 pose proof (m _ J) as j0;rewrite ArithmeticLambdaWorkerProfile.prefix_rename in j0.
 eapply (open_path K (ren f q) (rn f n)(rn f a)(rn f w)(rn f k));[exact j0|];intros L g U mv j;cbn [rename_formula].
 pose proof (mv _ (m _ P)) as pp;rewrite !frame_rename in pp;pose proof (mv _ (m _ Q)) as qq;rewrite !frame_rename in qq.
 pose proof (mv _ h) as hh;rewrite ArithmeticNormalHistorySyntax.history_rename in hh.
 exact (ArithmeticParallelHistoryLockstep.ends L (ren g (ren f p))(ren g (ren f q)) _ _ _ _ _ _ (rn g T) U pp qq (mv _ (m _ E)) hh j).
Qed.
Definition selected G p W R f a z dom name (P:derives G (frame p))(M:derives G (raw W R (Succ W)))(N:derives G (check R (Succ W) Natural [name;Zero]))
 (F:derives G (Eq f (lam dom (var name))))(H:derives G (beta p f a z)):derives G (Eq z a).
Proof.
 eapply ArithmeticSelectedSubstitutionLeaves.selected_cross;[exact M|eapply and_left;exact P|exact N|].
 eapply (ArithmeticTypedSourceParallelContractum.from_effect _ p dom).
 eapply ArithmeticParallelPassEffect.transport;[exact F|apply eq_reflexivity|apply or_right;exact H].
Qed.
Theorem endpoint G p q s W R n r u F A k z f a dom name (P:derives G (frame p))(S0:derives G (frame s))(M:derives G (raw W R (Succ W)))
 (N:derives G (check R (Succ W) Natural [name;Zero]))(E:derives G (Eq f (lam dom (var name))))(H:derives G (capture p q s n r u F A k z f a)):derives G (Eq u A).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ H)) as paths.
 eapply (paired G p s n z a u A k P S0);[eapply selected;[exact P|exact M|exact N|exact E|eapply and_left;eapply and_right;exact H]|eapply and_left;exact paths|eapply and_right;eapply and_right;exact paths].
Qed.
End ArithmeticCapturedArgumentEndpoint.
Print Assumptions ArithmeticCapturedArgumentEndpoint.endpoint.
