(** Reassemble the lambda and its product type at the genuine destination
    from three normal, typed children sharing one weakened context. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds
 ArithmeticNormalizedProgram ArithmeticFusedZeroSelection ArithmeticNormalCallBounds ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedVariable
 ArithmeticSourceTypedEndpoint ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroBinderTyping ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope ArithmeticProductEndpointTyping
 ArithmeticNormalConstructors ArithmeticContextInsertionSyntax ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport ArithmeticCallBounds.
Module ArithmeticLambdaEndpointTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation head:=ArithmeticNormalCallBounds.both_head.
Local Abbreviation aux:=ArithmeticNormalizedProgram.query.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation quote:=ArithmeticFusedDomainQuotation.capacity.
Local Abbreviation scope:=ArithmeticPolynomialWorkerScope.capacity.
Local Opaque iterate.
Definition cost n D t T:=sum [aux ty [n;D;t;T];head n t].
Lemma cost_sub n D t c f:subst_term f (cost n D t c)=cost (subst_term f n)(subst_term f D)(subst_term f t)(subst_term f c).
Proof. unfold cost,sum,aux;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma cost_height:height (cost (Var 0)(Var 1)(Var 2)(Var 3))<=256. Proof. vm_compute;lia. Qed.
Definition size G L n D t T (N:derives G (Le n L)) (B:derives G (Le D L)) (Z:derives G (Le t L)) (C:derives G (Le T L)):
 derives G (Le (cost n D t T)(iterate 256 L)).
Proof. assert (all:forall i,derives G (Le (nth i [n;D;t;T] Zero) L)) by (intros [|[|[|[|i]]]];cbn [nth];try assumption;destruct i;apply zero).
 pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)(Var 3)) G _ L all) as h;rewrite cost_sub in h;eapply transitive;[exact h|apply height_monotone;exact cost_height]. Qed.
Definition lambda G Q L n D X t Y a av b bv c cv (M:derives G (conditions Q))
 (BS:derives G (Le (iterate 256 L)(syntax_bound Q))) (BN:derives G (Le (iterate 256 L)(normal_bound Q)))
 (N:derives G (Le n L)) (D0:derives G (Le D L)) (U:derives G (Le (Lam X t) L)) (V:derives G (Le (Pi X Y) L)) (C0:derives G (Le c L))
 (A:derives G (typed Q n D X (srt a))) (C:derives G (typed Q (Succ n)(ext D X) Y (srt b)))
 (B:derives G (typed Q (Succ n)(ext D X) t Y)) (NA:derives G (raw Q Natural [a;av])) (NB:derives G (raw Q Natural [b;bv]))
 (NC:derives G (raw Q Natural [c;cv])) (mx:derives G (raw Q Maximum [Succ av;bv;cv])):derives G (endpt Q n D (Lam X t)(Pi X Y) c).
Proof.
 pose proof (ArithmeticProductEndpointTyping.product _ _ _ _ _ _ _ _ _ _ _ _ _ M BS BN N D0 V C0 A C NA NB NC mx) as formed.
 pose proof (size _ _ _ _ _ _ N D0 U V) as sz.
 assert (both:derives G (Le (head n (Lam X t))(normal_bound Q))) by (eapply transitive;[|eapply transitive;[exact sz|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick).
 assert (cs:derives G (Le (scope L) (syntax_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 83 ArithmeticPolynomialWorkerScope.capacity_subst ArithmeticSourceTypedEndpoint.scope_height),reflexive|eapply transitive;[apply (height_monotone 83 256);lia|exact BS]]).
 assert (cq:derives G (Le (quote L) (normal_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 107 ArithmeticSourceTypedEndpoint.quote_sub ArithmeticSourceTypedEndpoint.quote_height),reflexive|eapply transitive;[apply (height_monotone 107 256);lia|exact BN]]).
 apply and_intro;[|apply and_intro;[|exact formed]].
 - eapply (ArithmeticFusedZeroBinderTyping.lambda _ Q n D X Y t a av b bv L);[exact M|exact cs|exact cq|exact N| |eapply and_right;exact A|eapply and_left;exact A|eapply and_left;exact C|exact NA|exact NB|eapply and_right;exact C|eapply and_left;exact B|].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact U].
   + eapply transitive;[|eapply transitive;[exact sz|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick.
 - eapply (ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.LamNode);[exact (normal_model _ _ M)|eapply and_right;exact A|eapply and_right;exact B|].
   eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true _ _)|exact both].
Qed.
End ArithmeticLambdaEndpointTyping.
Print Assumptions ArithmeticLambdaEndpointTyping.lambda.
