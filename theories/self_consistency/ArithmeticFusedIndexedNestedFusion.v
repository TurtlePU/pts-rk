(** The physical rank-one beta step and the original rank-zero closure body have the same subject. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult
 ArithmeticRawInterchangeOperations ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticEnvironmentMapSetup ArithmeticNumericConstructors ArithmeticRawReplacementProgram ArithmeticFusedIndexedCompositionSyntax
 ArithmeticFusedIndexedComposition ArithmeticFusedIndexedCompositionWorker ArithmeticFusedIndexedNestedSetup ArithmeticFusedIndexedNestedSeed
 ArithmeticFusedIndexedNestedModel ArithmeticFusedIndexedNestedReserve ArithmeticFusedIndexedNestedPhysical.
Module ArithmeticFusedIndexedNestedFusion.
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
Local Abbreviation single K n h U y:=(ArithmeticHereditaryFacts.fact (worker_table K)(Succ (worker_bound K)) subform [Zero;Zero;n;h;U;y]).
Definition facts K J n C0 E F t D h U X V x y:=And (conditions K) (And (conditions J) (And (sh K E F)
 (And (rep K Zero n (ext E U) t x) (And (rep K Zero (Succ n) (ext F fresh) t h)
 (And (ty J n C0 (lam D h) X) (And (ty J n C0 U V) (single K n h U y))))))).
Lemma facts_ren K J n C0 E F t D h U X V x y f:rename_formula f (facts K J n C0 E F t D h U X V x y)=
 facts (rename_parameters f K)(rename_parameters f J)(rn f n)(rn f C0)(rn f E)(rn f F)(rn f t)(rn f D)(rn f h)
 (rn f U)(rn f X)(rn f V)(rn f x)(rn f y).
Proof. unfold facts;cbn [rename_formula];rewrite !conditions_rename,ArithmeticSupportedLiftResult.shifted_rename,!ArithmeticTypedEnvironmentSyntax.replaced_rename,
 !ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticHereditaryFacts.fact_rename, !ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac field a:=first [exact a|exact (and_left _ _ _ a)|let b:=constr:(and_right _ _ _ a) in field b].
Definition at_table G K J Q table n C0 E F t D h U X V x y (m:derives G (P.conditions Q))
 (mark:derives G (A.conditions (A.Parameters (N.base (P.naturality Q)) table U))) (price:derives G (Le (B.reserve K J) (P.bound Q)))
 (f:derives G (facts K J n C0 E F t D h U X V x y)):derives G (Eq y x).
Proof.
 assert (mk:derives G (conditions K)) by (field f). assert (mj:derives G (conditions J)) by (field f).
 assert (rx:derives G (rep K Zero n (ext E U) t x)) by (field f).
 assert (rh:derives G (rep K Zero (Succ n) (ext F fresh) t h)) by (field f).
 pose (a:=B.raw _ _ _ _ _ _ _ _ mk m price rx). pose (b:=B.raw _ _ _ _ _ _ _ _ mk m price rh).
 eapply (ArithmeticFusedIndexedComposition.agreement G Q table t n Zero U (ext E U) (ext F fresh) x h y).
 - apply and_intro;[exact m|apply and_intro;[field mark|apply and_intro;[field mark|apply zero]]].
 - apply and_intro;[apply zero|apply and_intro;[|apply and_intro;[exact a|apply and_intro;[exact b|]]]].
   + eapply (ArithmeticFusedIndexedNestedSeed.start G (A.Parameters (N.base (P.naturality Q)) table U) E F).
     * exact mark.
     * eapply (B.worker G K J Q ArithmeticHereditaryProgram.EnvShift [E;F]);[exact mk|exact m|exact price|field f].
     * eapply ArithmeticNumericConstructors.zero;[exact (RR.completion_model _ _ m)|exact (N.zero_guard _ _ (P.naturality_conditions _ _ m))].
     * exact (RR.raw_field _ _ _ [n;ext E U;t;x] 1 a).
     * exact (RR.raw_field _ _ _ [Succ n;ext F fresh;t;h] 1 b).
   + eapply (B.substitute G K J Q n C0 D h U X V y);[exact mk|exact mj|exact m|exact price|field f|field f|field f].
Defined.
Definition in_model G K J Q n C0 E F t D h U X V x y (m:derives G (P.conditions Q)) (price:derives G (Le (B.reserve K J) (P.bound Q)))
 (f:derives G (facts K J n C0 E F t D h U X V x y)):derives G (Eq y x).
Proof.
 pose (map:=N.base (P.naturality Q)). eapply (ArithmeticFusedIndexedNestedModel.choose G map U).
 - exact (N.map_conditions _ _ (P.naturality_conditions _ _ m)).
 - pose proof (B.worker G K J Q subform [Zero;Zero;n;h;U;y] (ltac:(field f)) m price (ltac:(field f))) as row.
   exact (RR.old_field _ _ _ [Zero;Zero;n;h;U;y] 4 row).
 - intros H i mv T mark.
   pose proof (mv _ f) as ff;rewrite facts_ren in ff.
   pose proof (mv _ m) as mm;rewrite P.conditions_rename in mm.
   pose proof (mv _ price) as pp;cbn [rename_formula] in pp;rewrite B.reserve_ren,P.bound_rename in pp.
   unfold map in mark;rewrite <-N.base_rename,P.naturality_rename in mark.
   eapply at_table;[exact mm|exact mark|exact pp|exact ff].
Defined.
Definition agreement G K J n C0 E F t D h U X V x y (f:derives G (facts K J n C0 E F t D h U X V x y)):derives G (Eq y x).
Proof.
 eapply (ArithmeticFusedIndexedCompositionWorker.construct G (B.reserve K J)).
 intros H i mv Q m price upper. rewrite B.reserve_ren in price.
 pose proof (mv _ f) as ff;rewrite facts_ren in ff.
 eapply in_model;[exact m|exact price|exact ff].
Defined.
End ArithmeticFusedIndexedNestedFusion.
Print Assumptions ArithmeticFusedIndexedNestedFusion.agreement.
