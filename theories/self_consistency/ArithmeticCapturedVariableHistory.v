(** The body of an identity function remains its original variable throughout
    the actual shorter suffix, even when its annotation changes. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality
 ArithmeticNormalHistorySyntax ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelHistorySortAgreement ArithmeticParallelHistoryMembership
 ArithmeticGreedyProductProjection ArithmeticCapturedLambdaProjection ArithmeticTypedSourceParallelContractum ArithmeticLambdaWorkerProfile ArithmeticSourceModelWitnesses.
Module ArithmeticCapturedVariableHistory.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition one G p n x y a (M:derives G (frame p))(F:derives G (actual p n x y))(E:derives G (Eq x (var a))):derives G (Eq y (var a)).
Proof.
 eapply (ArithmeticParallelPassFunctionality.split_obs G p n x y);[exact M|apply or_right;exact F|apply imp_intro;eapply transitivity;[apply symmetry,here|apply under;exact E]|].
 intros K f m k b c eq;pose proof (m _ E) as z;cbn [rename_formula] in z;rewrite ArithmeticArgumentPruning.unary_rename in z.
 apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct K TVar (ArithmeticBinaryConstructors.tag k));[destruct k;discriminate|eapply transitivity;[apply symmetry;exact z|exact eq]].
Qed.
Definition history G p n a y r K (M:derives G (frame p))(H:derives G (hist (p 0)(p 5) n (var a) y r K)):derives G (Eq y (var a)).
Proof.
 pose (cfg:=Config (p 0)(p 5) n K r y (Pinned (var a))).
 assert (cl:derives G (ArithmeticParallelHistoryInvariant.closure cfg)).
 { do 2 apply all_intro;do 2 apply imp_intro;eapply (one _ (ArithmeticParallelPassObservation.ren S (ArithmeticParallelPassObservation.ren S p))(rn S(rn S n))(Var 1)(Var 0)(rn S(rn S a)));
 [ArithmeticParallelHistorySortAgreement.twice M frame_rename|apply under,here|apply here]. }
 eapply (ArithmeticParallelHistoryInvariant.suffix G cfg r (var a));[exact cl|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H|eapply ArithmeticNormalHistorySyntax.initial;exact H|apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact H|apply eq_reflexivity].
Qed.
Theorem terminal G v p n f F r A name X (M:derives G (frame (shared v p)))(E:derives G (Eq f (lam A (var name))))
 (P:derives G (pre ((shared v p) 0)((shared v p) 5) n f F r))
 (use:forall J g ann,ext G J g->derives J (Eq (rn g F)(lam ann (var (rn g name))))->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticCapturedLambdaProjection.projected G v p n f F r A (var name) X M E P).
 intros J g q ann b L K mv obs price H.
 pose proof (and_right _ _ _ (and_right _ _ _ H)) as body;rewrite ArithmeticArgumentPruning.unary_rename in body.
 eapply (use J g ann mv);eapply transitivity;[eapply and_left;exact H|apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|eapply history;[exact obs|exact body]]].
Qed.
End ArithmeticCapturedVariableHistory.
Print Assumptions ArithmeticCapturedVariableHistory.terminal.
