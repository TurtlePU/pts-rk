(** The original variable-headed application supplies both the substitution
    square and its scopes at the selected slot. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSelectedStampWitness ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSymbolicSelectedAlignment ArithmeticSelectedVariableClassifier ArithmeticFusedSymbolicInnerClassifier ArithmeticFusedSymbolicTypedClassifier
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceVariableAction ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticProjectedRawInput ArithmeticScopeViews ArithmeticTypingScopes ArithmeticDomainSyntax ArithmeticNormalCallBounds
 ArithmeticFusedSymbolicClassifierSquare ArithmeticFusedZeroFrameProvider ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicClassifierSite.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation typed:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam). Local Abbreviation env:=(binary GExtend). Local Abbreviation site:=ArithmeticFusedSymbolicTypedClassifier.data.
Local Abbreviation width:=ArithmeticFusedSymbolicTypedClassifier.width. Local Abbreviation size:=ArithmeticFusedSymbolicTypedClassifier.size.
Local Abbreviation both:=ArithmeticNormalCallBounds.both_head. Local Abbreviation rnP:=rename_parameters.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in get v].
Definition input G X K n E A B c x U V v body (M:derives G (conditions(obs X)))(K0:derives G (ArithmeticOccurrenceCopyDescent.models K))
 (idx:derives G (ArithmeticOccurrenceVariableAction.num K c Zero))
 (src:derives G (ArithmeticOriginalApplicationOccurrences.origin X (Succ n)(env E (pi A B))(var c)x (pi U V) v))
 (ht:derives G (typed (obs X) n E (lam A body)(pi A B))):
 derives G (ArithmeticFusedSymbolicTypedClassifier.input (obs X)(site E A B body n c x v)).
Proof.
 pose (parts:=and_left _ _ _ (and_right _ _ _ src));pose (op:=and_left _ _ _ parts).
 pose (num:=ArithmeticFusedSymbolicSelectedAlignment.source_number G (obs X)(Succ n)(env E (pi A B)) c (pi(v 0)(v 1)) K Zero M op K0 idx).
 pose (shift:=ArithmeticSelectedVariableClassifier.variable_shift G (obs X) n E (pi A B) c (pi(v 0)(v 1)) M num op).
 pose (two:=ArithmeticFusedSymbolicInnerClassifier.children G (syntax_bound(obs X))(syntax_table(obs X)) Zero A B (v 0)(v 1)(original_model _ _ M) shift).
 apply and_intro;[exact ht|apply and_intro;[get parts|apply and_intro;[get parts|apply and_intro;[get two|get parts]]]].
Defined.
Definition scopes G P n E U A B x D T Z (M:derives G (conditions P))
 (hu:derives G (typed P n E U (pi A B)))(hx:derives G (typed P (Succ n)D x T))
 (go:forall J f,ext G J f->sc J (rn f n)(rn f U)->sc J (Succ(rn f n))(rn f B)->sc J (Succ(rn f n))(rn f x)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticFusedSymbolicClassifierSquare.fresh G (size P));intros J f R m mr;rewrite ArithmeticFusedSymbolicTypedClassifier.size_ren in mr.
 pose (Q:=rnP f P);eapply (ArithmeticFusedSymbolicTypedClassifier.norm J (size Q) R (both(width Q)(width Q)));intros K h H mh mn.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;pose (g:=fun i=>h(f i));pose (carry:=ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ m mh).
 pose (S0:=rnP h Q);pose proof (mh _ (m _ M)) as ms;rewrite !conditions_rename in ms.
 pose proof (mh _ mr) as m0;rewrite model_rename in m0;cbn [rename_term] in m0;rewrite ArithmeticFusedSymbolicTypedClassifier.size_ren in m0.
 rewrite ArithmeticFusedSymbolicTypedClassifier.both_ren,ArithmeticFusedSymbolicTypedClassifier.size_ren in mn.
 pose proof (mh _ (m _ hu)) as tu;rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!binary_rename,!rename_term_comp in tu.
 pose proof (mh _ (m _ hx)) as tx;rewrite !ArithmeticTypedEnvironmentSyntax.typing_rename,!rename_term_comp in tx.
 pose (typed_sc:=fun d ctx t a (ht:derives K (typed S0 d ctx t a))=>
 and_right _ _ _ (ArithmeticTypingScopes.typing_scopes K (normal_bound S0)(syntax_bound S0)(size S0)(both(width S0)(width S0))(syntax_table S0)
 (rn h R)(normal_table S0)H d ctx t a (reflexive _ _)(reflexive _ _)(original_model _ _ ms) m0 (normal_model _ _ ms) mn ht)).
 pose (sU:=typed_sc _ _ _ _ tu);pose (sX:=typed_sc _ _ _ _ tx).
 eapply (go K g carry);exists (size S0),(rn h R);split;try exact m0.
 - eapply and_left;exact sU.
 - eapply and_right;exact (ArithmeticScopeViews.node_children K PiNode (size S0)(rn h R)(rn g n)(rn g A)(rn g B) m0 (and_right _ _ _ sU)).
 - eapply and_left;exact sX.
Qed.
End ArithmeticFusedSymbolicClassifierSite.
Print Assumptions ArithmeticFusedSymbolicClassifierSite.input.
Print Assumptions ArithmeticFusedSymbolicClassifierSite.scopes.
