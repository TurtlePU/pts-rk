(** Compare a returned open classifier against any actual ordinary substitution row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult
 ArithmeticRawInterchangeOperations ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticEnvironmentMapSetup ArithmeticNumericConstructors ArithmeticRawReplacementProgram ArithmeticFusedIndexedCompositionSyntax
 ArithmeticFusedIndexedComposition ArithmeticFusedIndexedCompositionWorker ArithmeticFusedIndexedNestedSetup ArithmeticFusedIndexedNestedSeed
 ArithmeticFusedIndexedNestedModel ArithmeticFusedIndexedNestedReserve ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticFusedIndexedNestedRawClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module P:=ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Module RR:=ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Module N:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Module B:=ArithmeticFusedIndexedNestedReserve.ArithmeticFusedIndexedNestedReserve.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module C:=ArithmeticFusedIndexedCompositionSyntax.ArithmeticFusedIndexedCompositionSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation rep:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sh:=ArithmeticSupportedLiftResult.shifted.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation lam:=(binary TLam).
Local Abbreviation fresh:=(unary TVar Zero). Local Abbreviation subform:=ArithmeticHereditaryProgram.SubstituteForm.

Definition data K L R n E F t h U x y:=And (conditions K) (And (ArithmeticCheckerFacts.model L R (Succ L))
 (And (sh K E F) (And (rep K Zero n (ext E U) t x) (And (rep K Zero (Succ n) (ext F fresh) t h)
 (ArithmeticCheckerFacts.fact R (Succ L) Substitute [Zero;U;h;y]))))).
Lemma data_ren K L R n E F t h U x y f:rename_formula f (data K L R n E F t h U x y)=
 data (rename_parameters f K) (rn f L)(rn f R)(rn f n)(rn f E)(rn f F)(rn f t)(rn f h)(rn f U)(rn f x)(rn f y).
Proof. unfold data;cbn [rename_formula];rewrite conditions_rename,ArithmeticCheckerFacts.model_rename,ArithmeticSupportedLiftResult.shifted_rename,
 !ArithmeticTypedEnvironmentSyntax.replaced_rename,ArithmeticCheckerFacts.fact_rename;cbn [map rename_term];
 rewrite !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition at_table G K L R Q table n E F t h U x y (m:derives G (P.conditions Q))
 (mark:derives G (A.conditions (A.Parameters (N.base (P.naturality Q)) table U))) (price:derives G (Le (B.reserve K K) (P.bound Q)))
 (budget:derives G (Le L (P.bound Q))) (d:derives G (data K L R n E F t h U x y)):derives G (Eq y x).
Proof.
 assert (mk:derives G (conditions K)) by (field d).
 assert (rx:derives G (rep K Zero n (ext E U) t x)) by (field d).
 assert (rh:derives G (rep K Zero (Succ n) (ext F fresh) t h)) by (field d).
 pose (a:=B.raw _ _ _ _ _ _ _ _ mk m price rx). pose (b:=B.raw _ _ _ _ _ _ _ _ mk m price rh).
 eapply (ArithmeticFusedIndexedComposition.agreement G Q table t n Zero U (ext E U) (ext F fresh) x h y).
 - apply and_intro;[exact m|apply and_intro;[field mark|apply and_intro;[field mark|apply zero]]].
 - apply and_intro;[apply zero|apply and_intro;[|apply and_intro;[exact a|apply and_intro;[exact b|]]]].
   + eapply (ArithmeticFusedIndexedNestedSeed.start G (A.Parameters (N.base (P.naturality Q)) table U) E F).
     * exact mark.
     * eapply (B.worker G K K Q ArithmeticHereditaryProgram.EnvShift [E;F]);[exact mk|exact m|exact price|field d].
     * eapply ArithmeticNumericConstructors.zero;[exact (RR.completion_model _ _ m)|exact (N.zero_guard _ _ (P.naturality_conditions _ _ m))].
     * exact (RR.raw_field _ _ _ [n;ext E U;t;x] 1 a).
     * exact (RR.raw_field _ _ _ [Succ n;ext F fresh;t;h] 1 b).
   + eapply RR.export;[exact m|]. eapply (ArithmeticModelCarrier.original_fact G L (P.bound Q) R (P.syntax_table Q)).
     exact budget. field d. exact (RR.syntax_model _ _ m). field d.
Defined.
Definition in_model G K L R Q n E F t h U x y (m:derives G (P.conditions Q))
 (price:derives G (Le (B.reserve K K) (P.bound Q))) (budget:derives G (Le L (P.bound Q)))
 (d:derives G (data K L R n E F t h U x y)):derives G (Eq y x).
Proof.
 pose (map:=N.base (P.naturality Q)). eapply (ArithmeticFusedIndexedNestedModel.choose G map U).
 - exact (N.map_conditions _ _ (P.naturality_conditions _ _ m)).
 - eapply transitive;[|exact budget]. apply ArithmeticDiscreteOrder.reflects.
   eapply (ArithmeticCheckerFacts.field_bound G R (Succ L) Substitute [Zero;U;h;y] 1);field d.
 - intros H i mv T mark.
   pose proof (mv _ d) as dd;rewrite data_ren in dd.
   pose proof (mv _ m) as mm;rewrite P.conditions_rename in mm.
   pose proof (mv _ price) as pp;cbn [rename_formula] in pp;rewrite B.reserve_ren,P.bound_rename in pp.
   pose proof (mv _ budget) as bb;cbn [rename_formula] in bb;rewrite P.bound_rename in bb.
   unfold map in mark;rewrite <-N.base_rename,P.naturality_rename in mark.
   eapply at_table;[exact mm|exact mark|exact pp|exact bb|exact dd].
Defined.
Definition agreement G K L R n E F t h U x y (d:derives G (data K L R n E F t h U x y)):derives G (Eq y x).
Proof.
 eapply (ArithmeticFusedIndexedCompositionWorker.construct G (Add (B.reserve K K) L)).
 intros H i mv Q m price upper. cbn [rename_term] in price;rewrite B.reserve_ren in price.
 pose proof (mv _ d) as dd;rewrite data_ren in dd.
 eapply in_model;[exact m|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact price]|
 eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact price]|exact dd].
Defined.
End ArithmeticFusedIndexedNestedRawClassifier.
Print Assumptions ArithmeticFusedIndexedNestedRawClassifier.agreement.
