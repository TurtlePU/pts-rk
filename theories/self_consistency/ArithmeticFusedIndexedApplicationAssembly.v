(** Assemble the five original source observations and their computed classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSubstitutionModelRecovery
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardOffsetSetup ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider ArithmeticFusedPathAnnotation ArithmeticFusedGradedLookup ArithmeticFusedInsertionPaths
 ArithmeticFusedFutureGuardedWorld ArithmeticFusedScopedPaths ArithmeticFusedResidualObservation ArithmeticFusedJointPathLambda ArithmeticElementaryNaturalityResult
 ArithmeticFusedIndexedProductPath ArithmeticFusedIndexedProductStart ArithmeticFusedIndexedProductAssembly ArithmeticFusedIndexedApplicationInputs
 ArithmeticFusedIndexedApplicationStart ArithmeticFusedIndexedApplicationSeed ArithmeticFusedIndexedApplicationPathSyntax ArithmeticFusedIndexedApplicationModels
 ArithmeticFusedIndexedApplicationVertex ArithmeticFusedIndexedApplicationSquare ArithmeticFusedIndexedApplicationValidity.
Module ArithmeticFusedIndexedApplicationAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation vv f v:=(fun k=>rn f (v k)).
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation ren:=ArithmeticFusedFutureGuardedWorld.ren. Local Abbreviation core:=ArithmeticFusedFutureGuardedWorld.core.
Local Abbreviation price:=ArithmeticFusedFutureGuardedWorld.price. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation std q:=(ArithmeticTypingOffsetParameters.standards q).
Local Abbreviation size q:=(ArithmeticStandardOffsetSetup.src_bound (std q)). Local Abbreviation aux q:=(ArithmeticStandardOffsetSetup.src_aux (std q)).
Local Abbreviation rs:=ArithmeticSubstitutionModelRecovery.size. Local Abbreviation nf:=ArithmeticFusedPathAnnotation.normal.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation ns:=ArithmeticFusedIndexedProductStart.node_size. Local Abbreviation ss:=ArithmeticFusedIndexedProductStart.sort_size.
Local Abbreviation fixed:=ArithmeticFusedIndexedApplicationInputs.fixed. Local Abbreviation children:=ArithmeticFusedIndexedApplicationInputs.children.
Local Abbreviation result:=ArithmeticFusedIndexedApplicationInputs.result. Local Abbreviation models:=ArithmeticFusedIndexedApplicationModels.models.
Local Abbreviation costs:=ArithmeticFusedIndexedApplicationModels.costs. Local Abbreviation state:=ArithmeticFusedIndexedApplicationSquare.state.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition witness P (v:nat->term) nt st X D Z j:=let q:=core P in
 let joint:=ArithmeticFusedIndexedProductAssembly.support P (v 0) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 11) (v 13)
 (ns q (v 0)) nt (ss q (v 0)) st in
 ArithmeticFusedIndexedApplicationVertex.Parameters joint (v 15) j (v 13) (v 14) (v 12)
 (node Zero (v 4) (v 5) (v 6) (pi (v 8) (v 9))) (node Zero (v 4) (v 5) (v 7) (v 8))
 (node Zero (v 4) (v 5) (v 10) (sort (v 13))) X D Z (v 1).
Definition at_start G P (v:nat->term) R T X D Z j s nt st (q:=core P) (c:=v 15) (w:=v 0) (n:=v 4)
 (p:=witness P v nt st X D Z j)
 (num:derives G (fixed P v)) (obs:derives G (children P v)) (mt:derives G (models c (rs (price P)) (size q) (aux q) R T X D Z))
 (sq:derives G (state q (price P) c n (v 7) (v 9) (v 10) j s))
 (opened:derives G (And (ArithmeticFusedPathAnnotation.models q w (ns q w) nt (ss q w) st)
 (ArithmeticFusedPathAnnotation.state q w (ns q w) nt (ss q w) st n (v 8)))):derives G (result P v).
Proof.
 pose proof (and_left _ _ _ num) as mq.
 assert (depth:derives G (Le n w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|field obs]).
 pose proof (and_left _ _ _ (and_right _ _ _ obs)) as before. pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ obs))) as after.
 assert (sz:forall n t,derives G (nf q n t)->derives G (Le t (low q))) by (intros z t h;apply ArithmeticDiscreteOrder.reflects;
 exact (field_bound G _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [z;t] 1 h)).
 assert (sub:derives G (fact (ArithmeticTypingOffsetParameters.src_original q) (Succ (low q)) Substitute [Zero;v 7;v 9;s])) by (field sq).
 assert (bs:derives G (Le s (low q))) by (apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Substitute [Zero;v 7;v 9;s] 3 sub)).
 assert (sh:forall t,derives G (ArithmeticFusedIndexedApplicationInputs.sorted q n w t)->
 derives G (ArithmeticFusedPathAnnotation.state q w (ns q w) nt (ss q w) st n t)).
 { intros t h;eapply and_right;eapply ArithmeticFusedIndexedProductStart.shape;[exact mq|field (and_left _ _ _ opened)|field (and_left _ _ _ opened)|field h|exact depth|field h]. }
 assert (nfpi:derives G (nf q n (pi (v 8) (v 9)))) by (eapply and_left;field obs).
 pose proof (and_right _ _ _ (ArithmeticFusedIndexedApplicationVertex.pi_children G q n (v 8) (v 9) mq nfpi)) as nb.
 eapply (ArithmeticFusedIndexedApplicationValidity.valid G p n (v 5) (app (v 6) (v 7)) (v 10)).
 - unfold ArithmeticFusedIndexedApplicationValidity.data,ArithmeticFusedIndexedApplicationVertex.resources,ArithmeticFusedIndexedProductPath.inputs,
 ArithmeticFusedJointPathLambda.resources;repeat first [solve [field num]|solve [field obs]|solve [field mt]|solve [field opened]|apply and_intro].
 - field obs.
 - eapply (ArithmeticFusedIndexedApplicationStart.start G p n (v 5) (v 6) (v 7) (v 8) (v 9) (v 10) s);
   [reflexivity|reflexivity|reflexivity|reflexivity|reflexivity|exact before|exact after| | | | | |field opened|apply sh;field obs|apply sh;field obs|apply sh;field obs|exact sq| | | | |].
   all: first [eapply ArithmeticFusedIndexedApplicationStart.node_fit;[exact mq|first [field (and_right _ _ _ before)|field (and_right _ _ _ after)]| |]|
   eapply transitive;[|exact (ArithmeticFusedIndexedProductAssembly.offset_room G q mq)]].
   all: first [exact bs|exact (sz _ _ nb)|field num|eapply (sz n);first [exact nfpi|field obs|
   eapply and_left;field obs]].
Defined.
End ArithmeticFusedIndexedApplicationAssembly.
Print Assumptions ArithmeticFusedIndexedApplicationAssembly.at_start.
