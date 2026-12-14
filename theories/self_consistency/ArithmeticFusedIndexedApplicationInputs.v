(** The application and its four formation observations at the frozen row. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticFusedFutureGuardedWorld
 ArithmeticFusedResidualObservation ArithmeticFusedGradedLookup ArithmeticFusedInsertionPaths ArithmeticFusedScopedPaths ArithmeticFusedPathAnnotation
 ArithmeticFusedIndexedProductPath ArithmeticFusedIndexedProductValidity ArithmeticFusedIndexedProductAssembly ArithmeticFusedIndexedApplicationBudget
 ArithmeticFusedIndexedApplicationSquare.
Module ArithmeticFusedIndexedApplicationInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp).
Local Abbreviation sort:=(unary TSort). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation core:=ArithmeticFusedFutureGuardedWorld.core. Local Abbreviation price:=ArithmeticFusedFutureGuardedWorld.price.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node. Local Abbreviation low:=ArithmeticTypingOffsetParameters.src_bound.
Local Abbreviation nf:=ArithmeticFusedPathAnnotation.normal. Local Abbreviation fee:=ArithmeticFusedIndexedProductValidity.fee.
Local Abbreviation V:=ArithmeticFusedResidualObservation.validity. Local Abbreviation look:=ArithmeticFusedGradedLookup.state.
Local Abbreviation vv f v:=(fun k=>rn f (v k)).
Definition arguments (w size seed g n D f u A B C a i b j c:term) (k:nat):=match k with
 |0=>w|1=>size|2=>seed|3=>g|4=>n|5=>D|6=>f|7=>u|8=>A|9=>B|10=>C|11=>a|12=>i|13=>b|14=>j|_=>c end.
Definition verified P (v:nat->term) n D t A:=V P (v 2) (v 3) (node Zero n D t A).
Definition sorted q n w t:=And (nf q n t) (Le t w).
Definition fixed P (v:nat->term):=let q:=core P in And (ArithmeticTypingOffsetSetup.conditions q)
 (And (ArithmeticFusedIndexedProductAssembly.rates P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 8) (v 9) (v 11) (v 13))
 (And (Le (fee (price P)) (low q))
 (And (fact (ArithmeticTypingOffsetParameters.src_original q) (Succ (low q)) Natural [v 11;v 12])
 (And (Le (sort (v 11)) (low q))
 (And (fact (ArithmeticTypingOffsetParameters.src_original q) (Succ (low q)) Natural [v 13;v 14])
 (And (Le (sort (v 13)) (low q)) (And (Le (v 15) (low q)) (ArithmeticFusedIndexedApplicationSquare.room q (price P) (v 15))))))))).
Definition children P (v:nat->term):=let q:=core P in let w:=v 0 in let n:=v 4 in let D:=v 5 in let f:=v 6 in let u:=v 7 in
 let A:=v 8 in let B:=v 9 in let C:=v 10 in let a:=v 11 in let b:=v 13 in
 And (Le (Add n (ArithmeticFusedFutureGuardedWorld.reach P)) w)
 (And (look q (v 2) (v 3) n D) (And (look q (v 2) (Succ (v 3)) (Succ n) (ext D A))
 (And (verified P v n D A (sort a)) (And (V P (v 2) (Succ (v 3)) (node Zero (Succ n) (ext D A) B (sort b)))
 (And (verified P v n D f (pi A B)) (And (verified P v n D u A) (And (verified P v n D C (sort b))
 (And (sorted q n w A) (And (sorted q n w (pi A B)) (And (sorted q n w u) (And (sorted q n w C) (nf q n f)))))))))))).
Definition result P (v:nat->term):=verified P v (v 4) (v 5) (app (v 6) (v 7)) (v 10).
Lemma fixed_ren P v f:rename_formula f (fixed P v)=fixed (ArithmeticFusedFutureGuardedWorld.ren f P) (vv f v).
Proof. unfold fixed,ArithmeticFusedIndexedProductAssembly.rates;cbn [rename_formula];
 rewrite ArithmeticTypingOffsetSetup.conditions_rename,ArithmeticFusedIndexedProductPath.funding_ren,ArithmeticFusedIndexedProductAssembly.support_ren,
 ArithmeticFusedIndexedProductValidity.fee_ren,!fact_rename,!ArithmeticArgumentPruning.unary_rename,ArithmeticFusedIndexedApplicationBudget.room_ren;reflexivity. Qed.
Lemma children_ren P v f:rename_formula f (children P v)=children (ArithmeticFusedFutureGuardedWorld.ren f P) (vv f v).
Proof. unfold children,verified,sorted,nf;cbn [rename_formula];rewrite !ArithmeticFusedGradedLookup.state_ren,!ArithmeticFusedResidualObservation.validity_ren,
 !ArithmeticFusedScopedPaths.node_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename,!fact_rename;
 cbn [map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma result_ren P v f:rename_formula f (result P v)=result (ArithmeticFusedFutureGuardedWorld.ren f P) (vv f v).
Proof. unfold result,verified;rewrite ArithmeticFusedResidualObservation.validity_ren,ArithmeticFusedScopedPaths.node_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
End ArithmeticFusedIndexedApplicationInputs.
