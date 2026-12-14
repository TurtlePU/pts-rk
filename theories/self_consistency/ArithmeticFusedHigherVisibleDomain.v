(** A product of two literal universes has exactly numerical grade one
    in the original typing and numeral graphs, for all universe labels. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFactTransport ArithmeticTreeDeductions ArithmeticTypingLeafValues ArithmeticMaximumFunctionality ArithmeticFusedHigherSelectedBody ArithmeticTypedSourceProductTyping
 ArithmeticTypedSourcePackets ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Module ArithmeticFusedHigherVisibleDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation sort:=(unary TSort). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation one:=(Succ Zero). Local Abbreviation number:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition sort_grade G P n D a c i (mp:derives G (conditions P))(typed:derives G (ty P n D (sort a)(sort c)))(num:derives G (number P c i)):derives G (Eq i Zero).
Proof.
 pose (code:=ArithmeticTreeDeductions.unary_injective _ _ _ _ (ArithmeticTypingLeafValues.sort_value _ _ _ _ _ _ _ _ _ _ (normal_model _ _ mp)typed)).
 eapply (ArithmeticFusedHigherSelectedBody.at_zero G _ _ _ i (original_model _ _ mp)).
 eapply ArithmeticFactTransport.transport;[|exact num];split;[apply symmetry;exact code|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition from_children G P n D a b r ca av cb bv (mp:derives G (conditions P))
 (shape:derives G (ArithmeticTypedSourceProductTyping.components P n D (sort a)(sort b) r ca av cb bv)):derives G (Eq r one).
Proof.
 pose (eA:=sort_grade G P n D a ca av mp ltac:(field shape)ltac:(field shape)).
 pose (eB:=sort_grade G P (Succ n)(ext D (sort a))b cb bv mp ltac:(field shape)ltac:(field shape)).
 pose (mx:=ArithmeticMaximumFunctionality.maximum_view G _ _ _ (Succ av)bv r (original_model _ _ mp) ltac:(field shape)).
 apply ArithmeticMaximumFunctionality.antisymmetric.
 - eapply ArithmeticMaximumFunctionality.least;[exact mx|eapply left_equality;[apply symmetry,successor;exact eA|apply reflexive]|eapply left_equality;[apply symmetry;exact eB|apply zero]].
 - eapply left_equality;[apply successor;exact eA|eapply and_left;exact mx].
Defined.
Theorem product G P n D a b c r (mp:derives G (conditions P))(nt:derives G (nf P n (pi (sort a)(sort b))))
 (typed:derives G (ty P n D (pi (sort a)(sort b))(sort c)))(num:derives G (number P c r)):derives G (Eq r one).
Proof.
 pose (kids:=ArithmeticTypedSourceProductTyping.expose G P n D (sort a)(sort b)c r mp nt num typed).
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 4);[|exact kids];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?ctx) _=>pose (m:=ArithmeticFusedZeroFrameWitnesses.raised 4 (ArithmeticTypedSourcePackets.bound P) G F);pose (k:=here ctx F) end.
 pose proof (m _ mp) as mq;rewrite conditions_rename in mq.
 unfold ArithmeticClauseFormula.up in k;rewrite !ArithmeticArgumentPruning.unary_rename in k.
 pose (g:=fun i=>4+i);exact (from_children _ (rename_parameters g P)(rn g n)(rn g D)(rn g a)(rn g b)(rn g r)(Var 3)(Var 2)(Var 1)(Var 0) mq k).
Qed.
End ArithmeticFusedHigherVisibleDomain.
Print Assumptions ArithmeticFusedHigherVisibleDomain.product.
