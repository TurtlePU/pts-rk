(** Assemble a projected product at its original sort from its two typed
    normal children and the original numeric product rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds
 ArithmeticNormalizedProgram ArithmeticFusedZeroSelection ArithmeticNormalCallBounds ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypedVariable
 ArithmeticCallBounds ArithmeticSourceTypedEndpoint ArithmeticFusedZeroBinderPrice ArithmeticFusedZeroBinderTyping ArithmeticFusedDomainQuotation ArithmeticPolynomialWorkerScope
 ArithmeticNormalConstructors ArithmeticContextInsertionSyntax ArithmeticFusedCompactVariableOrigin ArithmeticFactTransport ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticTypedSourceTransfer ArithmeticDiscreteOrder ArithmeticSelectedCodomainLeaves.
Module ArithmeticProductEndpointTyping.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticEquality.ArithmeticEquality
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation head:=ArithmeticNormalCallBounds.both_head.
Local Abbreviation aux:=ArithmeticNormalizedProgram.query.
Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation quote:=ArithmeticFusedDomainQuotation.capacity.
Local Abbreviation scope:=ArithmeticPolynomialWorkerScope.capacity.
Local Opaque iterate.
Definition cost n D t c:=sum [aux ty [n;D;t;srt c];head n t].
Lemma cost_sub n D t c f:subst_term f (cost n D t c)=cost (subst_term f n)(subst_term f D)(subst_term f t)(subst_term f c).
Proof. unfold cost,sum,aux;cbn [fold_right subst_term];rewrite !ArithmeticCallSyntax.invoke_subst,ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Lemma cost_height:height (cost (Var 0)(Var 1)(Var 2)(Var 3))<=256. Proof. vm_compute;lia. Qed.
Definition size G L n D t c (N:derives G (Le n L)) (B:derives G (Le D L)) (T:derives G (Le t L)) (C:derives G (Le c L)):
 derives G (Le (cost n D t c)(iterate 256 L)).
Proof. assert (all:forall i,derives G (Le (nth i [n;D;t;c] Zero) L)) by (intros [|[|[|[|i]]]];cbn [nth];try assumption;destruct i;apply zero).
 pose proof (expression_bound (cost (Var 0)(Var 1)(Var 2)(Var 3)) G _ L all) as h;rewrite cost_sub in h;eapply transitive;[exact h|apply height_monotone;exact cost_height]. Qed.
Definition product G Q L n D X Y a av b bv c cv (M:derives G (conditions Q))
 (BS:derives G (Le (iterate 256 L)(syntax_bound Q))) (BN:derives G (Le (iterate 256 L)(normal_bound Q)))
 (N:derives G (Le n L)) (D0:derives G (Le D L)) (T0:derives G (Le (Pi X Y) L)) (C0:derives G (Le c L))
 (A:derives G (typed Q n D X (srt a))) (B:derives G (typed Q (Succ n)(ext D X) Y (srt b)))
 (NA:derives G (raw Q Natural [a;av])) (NB:derives G (raw Q Natural [b;bv])) (NC:derives G (raw Q Natural [c;cv]))
 (mx:derives G (raw Q Maximum [Succ av;bv;cv])):derives G (typed Q n D (Pi X Y) (srt c)).
Proof.
 pose proof (size _ _ _ _ _ _ N D0 T0 C0) as sz.
 assert (both:derives G (Le (head n (Pi X Y))(normal_bound Q))) by (eapply transitive;[|eapply transitive;[exact sz|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick).
 assert (cs:derives G (Le (scope L) (syntax_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 83 ArithmeticPolynomialWorkerScope.capacity_subst ArithmeticSourceTypedEndpoint.scope_height),reflexive|eapply transitive;[apply (height_monotone 83 256);lia|exact BS]]).
 assert (cq:derives G (Le (quote L) (normal_bound Q))) by (eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ 107 ArithmeticSourceTypedEndpoint.quote_sub ArithmeticSourceTypedEndpoint.quote_height),reflexive|eapply transitive;[apply (height_monotone 107 256);lia|exact BN]]).
 apply and_intro.
 - eapply (ArithmeticFusedZeroBinderTyping.product _ Q n D X Y a av b bv L);[exact M|exact cs|exact cq|exact N| |eapply and_right;exact A|eapply and_left;exact A|eapply and_left;exact B|exact NA|exact NB|exact NC|exact mx|].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|exact T0].
   + eapply transitive;[|eapply transitive;[exact sz|exact BN]];unfold cost;ArithmeticFusedZeroSelection.pick.
 - eapply ArithmeticNormalConstructors.atomic;[exact (normal_model _ _ M)| |eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ true _ _)|exact both]].
   eapply (ArithmeticNormalConstructors.node _ ArithmeticBinaryConstructors.PiNode);[exact (normal_model _ _ M)|eapply and_right;exact A|eapply and_right;exact B|].
   eapply transitive;[exact (ArithmeticNormalCallBounds.kind_bound _ false _ _)|exact both].
Qed.
Definition join G P Q v n D u z g X Y a av b bv c cv (M:derives G (conditions Q)) (I:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (W:derives G (Le (syntax_bound P) v)) (BS:derives G (Le (iterate 1100 v)(syntax_bound Q))) (BN:derives G (Le (iterate 1100 v)(normal_bound Q)))
 (nn:derives G (Le n v)) (dd:derives G (Le D v)) (uu:derives G (Le u (iterate 301 v)))
 (E:derives G (Eq u (Pi X Y))) (K:derives G (Eq z (srt c))) (C:derives G (ArithmeticSelectedCodomainLeaves.sorted Q n D z g))
 (A:derives G (typed Q n D X (srt a))) (B:derives G (typed Q (Succ n)(ext D X) Y (srt b)))
 (NA:derives G (raw P Natural [a;av])) (NB:derives G (raw P Natural [b;bv])) (NC:derives G (raw P Natural [c;cv]))
 (mx:derives G (raw P Maximum [Succ av;bv;cv])):derives G (ArithmeticSourceTypedEndpoint.typed Q n D u z g).
Proof.
 assert (bound:derives G (Le c v)) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Natural [c;cv] 0 NC)|exact W]).
 assert (formation:derives G (typed Q n D (Pi X Y)(srt c))).
 { eapply (product G Q (iterate 301 v) n D X Y a av b bv c cv);[exact M| | | | |eapply left_equality;[exact E|exact uu]| |exact A|exact B| | | |].
   all:first [rewrite <-iterate_add;eapply transitive;[apply (height_monotone (256+301) 1100);lia|first [exact BS|exact BN]]
   |eapply transitive;[first [exact nn|exact dd|exact bound]|apply increasing]
   |eapply ArithmeticTypedSourceTransfer.numeric;[exact I|first [exact NA|exact NB|exact NC|exact mx]]]. }
 pose proof (symmetry _ _ _ E) as e;pose proof (symmetry _ _ _ K) as k.
 apply and_intro;[|apply and_intro;[|exact C]];eapply ArithmeticFactTransport.transport;[|eapply and_left;exact formation| |eapply and_right;exact formation];
 repeat first [split|exact tt|apply eq_reflexivity|assumption].
Qed.
End ArithmeticProductEndpointTyping.
Print Assumptions ArithmeticProductEndpointTyping.product.
Print Assumptions ArithmeticProductEndpointTyping.join.
