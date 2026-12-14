(** Both wires make the same choice on a variable, even when their two
    replacement terms differ. The above-cut branch returns its written
    predecessor variable directly from the existing raw clause. *)
From Stdlib Require Import List Lia.
From ManuscriptPositiveDescent Require Import CapRaw.
From ManuscriptDegreeDescent Require DegreeCaps.
From PTSrk.SelfConsistency Require Import ArithmeticShiftVariableShape ArithmeticShiftFunctionality
 ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableValues ArithmeticConstructorInversion
 ArithmeticGroundHornSyntax ArithmeticClauseArguments ArithmeticHornCases ArithmeticTreeDeductions ArithmeticArgumentPruning
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticDiscreteOrder.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation var:=(unary TVar).
Theorem paired_variable G sub W R j u v a x y Z (M:derives G(model W R(Succ W)))
 (X:derives G(action sub W R j u(var a)x))(Y:derives G(action sub W R j v(var a)y))
 (rigid:forall J f,move G J f->forall b,derives J(Eq(rn f x)(var b))->derives J(Eq(rn f y)(var b))->derives J(rename_formula f Z))
 (selected:sub=true->forall J f,move G J f->derives J(Eq(rn f x)(rn f u))->derives J(Eq(rn f y)(rn f v))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 destruct sub.
 2:{ pose(same:=ArithmeticShiftFunctionality.shift_unique _ _ _ _ _ _ _ M X Y).
     pose(view:=ArithmeticShiftVariableShape.variable_view _ _ _ _ _ _ M X).
     eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact view];unfold ArithmeticQuantifierBlocks.raise.
     match goal with |-derives (?F::?C) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block 1 G W F);
       eapply(rigid _ _ mv (Var 0));[exact(here C F)|eapply transitivity;[apply symmetry;exact(mv _ same)|exact(here C F)]] end. }
 eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar W R(Succ W)j u a x M X)].
 change(ArithmeticHornCases.branches [clause Below;clause Selected;clause Above] G W R(Succ W)(invoke Substitute[j;u;var a;x]) Z).
 split;[|split;[|split;[|exact tt]]];unfold ArithmeticHornCases.branch.
 all:match goal with |-derives (?F::ArithmeticBoundedQuantifierBlocks.context ?n _ _) _=>
  pose(mv:=ArithmeticSourceModelWitnesses.under_block n G W F);
  pose(h:=here (ArithmeticBoundedQuantifierBlocks.context n W G)F);
  pose proof(mv _ M)as raw;rewrite model_rename in raw;
  pose proof(mv _ Y)as right;unfold action in right;rewrite fact_rename in right;cbn [map] in right;
  rewrite ArithmeticArgumentPruning.unary_rename in right;
  lazymatch F with ArithmeticGroundHornSyntax.matrix (clause ?mode) _ _ _=>
  let arg:=constr:(ArithmeticClauseArguments.argument (F::ArithmeticBoundedQuantifierBlocks.context n W G) (clause mode) R(Succ W)Substitute
    [Var 0;Var 1;var(Var 2);output mode][j;u;var a;x]) in
  pose(cut:=arg 0(head_exact mode) h);pose(inop:=arg 1(head_exact mode)h);
  pose proof(arg 2(head_exact mode)h)as eqvar;
  change(derives (F::ArithmeticBoundedQuantifierBlocks.context n W G) (Eq(var(Var 2))(rn(fun i=>n+i)(var a)))) in eqvar;
  rewrite ArithmeticArgumentPruning.unary_rename in eqvar;
  pose(code:=ArithmeticTreeDeductions.unary_injective _ TVar _ _ eqvar);
  pose(num:=two_equal _ _ _ _ _ _ _ _ code (eq_reflexivity _ _) (input_fact _ mode R(Succ W)_ h));
  pose(out:=output_equation _ mode R(Succ W)j u a x h)
  end end.
 - apply(rigid _ _ mv (Var 2));[apply symmetry;exact out|].
   eapply transitivity;[|apply symmetry;exact eqvar].
   eapply ArithmeticSubstitutionVariableValues.below_value;[exact raw|exact num| |exact right].
   eapply right_equality;[exact cut|exact(and_left _ _ _(ArithmeticClauseArguments.tests _ _ _ _ _ h))].
 - apply(selected eq_refl _ _ mv);[eapply transitivity;[apply symmetry;exact out|exact inop]|].
   eapply ArithmeticSubstitutionVariableValues.selected_value;[exact raw| |exact right].
   eapply two_equal;[apply eq_reflexivity|exact cut|exact num].
 - apply(rigid _ _ mv (Var 3));[apply symmetry;exact out|].
   eapply ArithmeticSubstitutionVariableValues.above_value;[exact raw|exact num| | |exact right].
   + exact(ArithmeticClauseArguments.premise _ subst_above R(Succ W)_ 2 Natural[Var 3;Var 4] ltac:(cbn;lia) eq_refl h).
   + eapply left_equality;[exact cut|exact(and_left _ _ _(ArithmeticClauseArguments.tests _ _ _ _ _ h))].
Qed.
Print Assumptions paired_variable.
