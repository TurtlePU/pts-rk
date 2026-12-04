(** The actual full substitution chooses the numerical predecessor in the
    above-cutoff case. The same decoded predecessor is available to the
    erased substitution in the receiving checker. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticClauseArguments ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticSourceModelWitnesses ArithmeticConstructorInversion ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptErasureSubstitute Require Import RawWrites.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases ArithmeticHornCases.ArithmeticHornCases.
Local Abbreviation rn:=rename_term.
Theorem cases G W R k u a i x Z (M:derives G(model W R(Succ W)))(N:derives G(original W R Natural[a;i]))
 (d:derives G(sub W R k u(var a)x))
 (lo:forall J f,moves G J f->derives J(Le(Succ(rn f i))(rn f k))->derives J(rename_formula f Z))
 (eq:forall J f,moves G J f->derives J(Eq(rn f i)(rn f k))->derives J(rename_formula f Z))
 (hi:forall J f,moves G J f->forall b j,derives J(Eq(Succ j)(rn f i))->derives J(Le(rn f k)j)->
 derives J(original(rn f W)(rn f R)Natural[b;j])->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply run;[|exact(ArithmeticConstructorInversion.substitution_invert _ TVar _ _ _ _ _ _ _ M d)].
 change(branches [subst_below;subst_selected;subst_above] G W R(Succ W)(invoke Substitute[k;u;var a;x])Z).
 split;[|split;[|split;[|exact tt]]];unfold branch.
 all:match goal with |-derives (?F::?J) _=>pose(H:=here J F)end.
 all:lazymatch goal with H:=_ : derives _ (ArithmeticGroundHornSyntax.matrix ?c _ _ _) |- _=>
   let s:=eval compute in (ArithmeticClauseFormula.local_count c) in
   match goal with |-derives (?F::_) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_block s G W F)end end.
 all:pose proof(mv _ M)as m;rewrite model_rename in m;pose proof(mv _ N)as v;unfold original in v;rewrite fact_rename in v.
 - pose(ag:=input_agreement _ Below _ _ _ _ _ _ _ m v H).
   apply(lo _ _ mv);exact(ArithmeticSubstitutionVariableGuards.clause_side _ Below _ _ _ _ _ _ _ ag H).
 - pose(ag:=input_agreement _ Selected _ _ _ _ _ _ _ m v H).
   apply(eq _ _ mv);exact(ArithmeticSubstitutionVariableGuards.clause_side _ Selected _ _ _ _ _ _ _ ag H).
 - pose(ag:=input_agreement _ Above _ _ _ _ _ _ _ m v H).
   apply(hi _ _ mv (Var 3)(Var 4));[exact(and_right _ _ _ (and_right _ _ _ ag))| |].
   + eapply ArithmeticOrderDeductions.left_equality;[exact(and_left _ _ _ ag)|].
     exact(and_left _ _ _ (ArithmeticClauseArguments.tests _ subst_above _ _ _ H)).
   + exact(ArithmeticClauseArguments.premise _ subst_above R(Succ W)_ 2 Natural [Var 3;Var 4]ltac:(cbn;lia)eq_refl H).
Qed.
Print Assumptions cases.
