(** Read the source constructor and the selected numeral from an actual raw replacement. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBinaryConstructors
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticCheckerProgram ArithmeticRawReplacementProgram
 ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedIndexedNestedShape.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Module P:=ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup.
Module S:=ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax.
Module R:=ArithmeticRawReplacementProgram.ArithmeticRawReplacementProgram.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition view G K n E t x C (m:derives G (P.conditions K)) (h:derives G (S.raw K R.Replace [n;E;t;x]))
 (sort0:forall H f,move G H f->forall a,derives H (Eq (rn f t) (unary TSort a))->derives H (rename_formula f C))
 (var0:forall H f,move G H f->forall a i,derives H (Eq (rn f t) (unary TVar a))->
  derives H (S.target (P.rename_parameters f K) Natural [a;i])->derives H (rename_formula f C))
 (node:forall H f,move G H f->forall q a b,derives H (Eq (rn f t) (binary (tag q) a b))->derives H (rename_formula f C)):
 derives G C.
Proof.
 pose (W:=P.bound K). pose (M:=P.syntax_table K). pose (T:=P.raw_table K).
 eapply (R.cases G R.Replace W M (Succ W) T (Succ W) [n;E;t;x] C);
 [|exact (ArithmeticRawInterchangeOperations.raw_model _ _ m)|exact h].
 split;[|split;[|split;[|split;[|split;[|exact tt]]]]].
 all:unfold ArithmeticRelativeHornCases.branch,raise.
 - eapply (sort0 _ (fun i=>3+i) (ArithmeticFusedZeroFrameWitnesses.raised 3 W G _) (Var 2));apply symmetry.
   exact (ArithmeticRelativeHornArguments.argument _ R.sort_rule M (Succ W) T (Succ W) (R.slot R.Replace)
    [Var 0;Var 1;unary TSort (Var 2);unary TSort (Var 2)] [n;E;t;x] 2 eq_refl (here _ _)).
 - match goal with |- derives (?D::_) _ => pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 5 W G D) end.
   eapply (var0 _ (fun i=>5+i) mv (Var 2) (Var 3)).
   + apply symmetry;exact (ArithmeticRelativeHornArguments.argument _ R.variable_rule M (Succ W) T (Succ W) (R.slot R.Replace)
      [Var 0;Var 1;unary TVar (Var 2);Var 4] [n;E;t;x] 2 eq_refl (here _ _)).
   + pose proof (mv _ m) as m0;rewrite P.conditions_rename in m0.
     eapply ArithmeticRawInterchangeOperations.export;[exact m0|].
     exact (ArithmeticRelativeHornArguments.external_premise _ R.variable_rule M (Succ W) T (Succ W)
      (R.query R.Replace [n;E;t;x]) 0 Natural [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)).
 - eapply (node _ (fun i=>7+i) (ArithmeticFusedZeroFrameWitnesses.raised 7 W G _) PiNode (Var 2)(Var 3));apply symmetry.
   exact (ArithmeticRelativeHornArguments.argument _ (R.binder_rule false) M (Succ W) T (Succ W) (R.slot R.Replace)
    [Var 0;Var 1;binary TPi (Var 2)(Var 3);binary TPi (Var 4)(Var 5)] [n;E;t;x] 2 eq_refl (here _ _)).
 - eapply (node _ (fun i=>7+i) (ArithmeticFusedZeroFrameWitnesses.raised 7 W G _) LamNode (Var 2)(Var 3));apply symmetry.
   exact (ArithmeticRelativeHornArguments.argument _ (R.binder_rule true) M (Succ W) T (Succ W) (R.slot R.Replace)
    [Var 0;Var 1;binary TLam (Var 2)(Var 3);binary TLam (Var 4)(Var 5)] [n;E;t;x] 2 eq_refl (here _ _)).
 - eapply (node _ (fun i=>6+i) (ArithmeticFusedZeroFrameWitnesses.raised 6 W G _) AppNode (Var 2)(Var 3));apply symmetry.
   exact (ArithmeticRelativeHornArguments.argument _ R.application_rule M (Succ W) T (Succ W) (R.slot R.Replace)
    [Var 0;Var 1;binary TApp (Var 2)(Var 3);binary TApp (Var 4)(Var 5)] [n;E;t;x] 2 eq_refl (here _ _)).
Defined.
End ArithmeticFusedIndexedNestedShape.
Print Assumptions ArithmeticFusedIndexedNestedShape.view.
