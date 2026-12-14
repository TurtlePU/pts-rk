(** Open a capture at the original application and derive the facts needed by
    a lower-grade beta call on the returned lambda and its normalized argument. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum
 ArithmeticLambdaWorkerProfile ArithmeticParallelPassObservation ArithmeticApplicationResidualCases ArithmeticGreedyReturningApplication ArithmeticCapturedLambdaProjection
 ArithmeticCapturedContractumReadback ArithmeticNeutralClassifierReadback ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticFormulaActions
 ArithmeticFusedCompactVariableOrigin ArithmeticBinaryConstructors ArithmeticParallelPassViewSyntax ArithmeticScopeViews ArithmeticFactTransport ArithmeticGreedyProductProjection ArithmeticNeutralProjectionBudget.
Module ArithmeticCapturedBetaEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation it:=iterate.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation pre:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation raw:=ArithmeticParallelPassBounds.raw.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation recpt Q n a b z:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q) n a b z).
Local Abbreviation rawrow v p b a z:=(fact (p 1)(Succ(raw v)) Substitute [Zero;a;b;z]).
Local Opaque iterate.
(** Depth, context, final function/argument/result, classified domain and
    codomain, remaining pass count, raw result/function/argument. *)
Definition inputs Q v p q (s:nat->term):=And (conditions Q)(And (ready v p)(And (ready v q)
 (And (ty Q (s 0)(s 1)(s 2)(pi (s 5)(s 6)))(And (nf Q (s 0)(s 2))(And (nf Q (s 0)(s 3))(And (nf Q (s 0)(s 4))
 (And (Le (s 0) v)(And (Le (s 2)(it 301 v))(And (Le (it 3363 v)(syntax_bound Q))(And (Le (it 3363 v)(normal_bound Q))
 (And (pre (runs v)(p 4)(s 0)(s 8)(s 4)(s 7))(And (pre (runs v)(q 4)(s 0)(s 9)(s 2)(s 7))(pre (runs v)(q 4)(s 0)(s 10)(s 3)(s 7)))))))))))))).
Lemma inputs_ren Q v p q s f:rename_formula f (inputs Q v p q s)=inputs (rename_parameters f Q)(rn f v)(act f p)(act f q)(act f s).
Proof. unfold inputs;cbn [rename_formula];rewrite conditions_rename,!ArithmeticParallelPassBounds.ready_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,!iterate_rename,!ArithmeticLambdaWorkerProfile.prefix_rename,ArithmeticParallelPassBounds.runs_rename;reflexivity. Qed.
Definition answer Q (s:nat->term) ann b:=And (Eq (s 2)(lam ann b))(And (Eq ann (s 5))(And (typed Q (Succ(s 0))(xt(s 1)(s 5)) b (s 6))(recpt Q (s 0)(s 3) b (s 4)))).
Lemma answer_ren Q s ann b f:rename_formula f (answer Q s ann b)=answer (rename_parameters f Q)(act f s)(rn f ann)(rn f b).
Proof. unfold answer;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticFusedCompactVariableOrigin.typed_ren,ArithmeticBinaryConstructors.binary_rename,ArithmeticNeutralClassifierReadback.receipt_ren;reflexivity. Qed.
Definition body_scope G n f A b (H:sc G n f)(E:derives G (Eq f (lam A b))):sc G (Succ n) b.
Proof. destruct H as [W [R [m sc0]]];exists W,R;split;[exact m|].
 assert (sb:derives G (fact R (Succ W) Scope [n;lam A b])) by (eapply ArithmeticFactTransport.transport;[|exact sc0];repeat first [split|apply eq_reflexivity|exact E|exact tt]);eapply and_right;exact (ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ m sb).
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Definition at_lambda G Q v p q s ann b X (I:derives G (inputs Q v p q s))(E:derives G (Eq (s 9)(lam ann b)))(R:derives G (rawrow v p b (s 10)(s 8)))
 (S:sc G (s 0)(s 9))(A:sc G (s 0)(s 10))(Z:sc G (s 0)(s 8))
 (go:forall J f ann' b',ext G J f->derives J (answer (rename_parameters f Q)(act f s) ann' b')->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (body_scope _ _ _ _ _ S E) as bs.
 eapply (ArithmeticCapturedLambdaProjection.projected G v q (s 0)(s 9)(s 2)(s 7) ann b);[apply ArithmeticTypedSourceParallelContractum.shared_model;get I|exact E|get I|].
 intros J g fq ann' b' L K m frm win shape;pose proof (m _ I) as i0;rewrite inputs_ren in i0.
 pose proof (m _ R) as sub;rewrite fact_rename in sub;cbn [rename_term map] in sub;rewrite ArithmeticParallelPassBounds.raw_rename in sub.
 pose (Y:=rename_parameters g Q);pose (s0:=act g s);pose (v0:=rn g v);pose (p0:=act g p);pose (q0:=act g q).
 pose proof (and_left _ _ _ shape) as eq.
 pose proof (ArithmeticCapturedContractumReadback.body_typed J Y (s0 0)(s0 1)(s0 2)(s0 5)(s0 6) ann' b' ltac:(get i0) ltac:(get i0) ltac:(get i0) eq) as tf.
 eapply (go _ _ ann' b' m);apply and_intro;[exact eq|apply and_intro;[eapply and_left;exact tf|apply and_intro;[eapply and_right;exact tf|]]].
 eapply (ArithmeticCapturedContractumReadback.square J Y v0 p0 q0 fq (s0 0)(rn g ann)(rn g b)(s0 10)(s0 8)(s0 2)(s0 3)(s0 4)(s0 7) ann' b' L K);
 [get i0|apply ArithmeticTypedSourceParallelContractum.shared_model;get i0|apply ArithmeticTypedSourceParallelContractum.shared_model;get i0|exact frm|exact win|exact shape|exact sub|get i0|get i0|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m bs)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m A)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m Z)|get i0|get i0|get i0|get i0|get i0|get i0|get i0].
Qed.
Lemma model_comp Q g h:rename_parameters h (rename_parameters g Q)=rename_parameters (fun i=>h(g i)) Q.
Proof. unfold rename_parameters;rewrite map_parameters_compose;apply map_parameters_ext;intro t;apply ArithmeticEquality.rename_term_comp. Qed.
Theorem beta G Q v p q s X (I:derives G (inputs Q v p q s))(B:derives G (ArithmeticParallelPassViewSyntax.beta (shr v p)(s 9)(s 10)(s 8)))
 (S:sc G (s 0)(s 9))(A:sc G (s 0)(s 10))(Z:sc G (s 0)(s 8))
 (go:forall J f ann b,ext G J f->derives J (answer (rename_parameters f Q)(act f s) ann b)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticGreedyReturningApplication.open_beta;[exact B|];intros J g ann b m e sub;pose proof (m _ I) as i0;rewrite inputs_ren in i0.
 change (derives J (fact (rn g (p 1))(Succ(rn g (raw v))) Substitute [Zero;rn g(s 10);b;rn g(s 8)])) in sub;rewrite ArithmeticParallelPassBounds.raw_rename in sub.
 eapply (at_lambda J (rename_parameters g Q)(rn g v)(act g p)(act g q)(act g s) ann b);[exact i0|exact e|exact sub|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m S)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m A)|exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m Z)|].
 intros K h ann' b' mh a0;rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (go K (fun i=>h(g i)) ann' b' (join _ _ _ _ _ m mh));rewrite model_comp in a0;unfold answer,act in a0|-*;repeat rewrite ArithmeticEquality.rename_term_comp in a0;exact a0.
Qed.
End ArithmeticCapturedBetaEndpoint.
Print Assumptions ArithmeticCapturedBetaEndpoint.beta.
