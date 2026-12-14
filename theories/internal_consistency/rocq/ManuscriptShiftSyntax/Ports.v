(** Split a physical offset at the original and generated subjects of the
    same instruction. Every child address, including its cutoff, is literal. *)
From Stdlib Require Import List.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftNodeView ArithmeticOffsetShiftProgram
 ArithmeticBinaryConstructors ArithmeticCallArguments ArithmeticSourceModelWitnesses ArithmeticBoundedQuantifierBlocks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation edge X K:=(ArithmeticOffsetShiftProgram.fact K(Succ X)).
Local Abbreviation graph X R m K:=(ArithmeticOffsetShiftProgram.model X R m K(Succ X)).
Theorem split G b X R m K k d l r y Z (M:derives G(graph X R m K))
 (old:derives G(edge X K k d(binary(tag b)l r)y))
 (use:forall J f u v,mv G J f->derives J(Eq(rn f y)(binary(tag b)u v))->
 derives J(edge(rn f X)(rn f K)(rn f k)(rn f d)(rn f l)u)->
 derives J(edge(rn f X)(rn f K)(next b(rn f k))(rn f d)(rn f r)v)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(opened:=ArithmeticOffsetShiftNodeView.node_view G b X R m K k d l r y M old).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact opened].
 apply(use _ _ (Var 1)(Var 0)(ArithmeticSourceModelWitnesses.under_block 2 G X _));
 first[exact(and_left _ _ _(here _ _))|exact(and_left _ _ _(and_right _ _ _(here _ _)))|exact(and_right _ _ _(and_right _ _ _(here _ _)))].
Qed.
Theorem named G b X R m K k d l r u v (M:derives G(graph X R m K))
 (old:derives G(edge X K k d(binary(tag b)l r)(binary(tag b)u v))):
 derives G(And(edge X K k d l u)(edge X K(next b k)d r v)).
Proof.
 eapply split;[exact M|exact old|]. intros J f first second mv0 eq left right.
 rewrite binary_rename in eq. cbn[rename_formula];rewrite !ArithmeticOffsetShiftProgram.fact_rename,next_rename.
 pose(back:=ArithmeticEquality.symmetry _ _ _ eq).
 apply and_intro;eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(binary_first _ _ _ _ _ _ back)|exact left|
  apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact(binary_second _ _ _ _ _ _ back)|exact right].
Qed.

Definition subject op (a:env):=match op with
 |sort_case=>unary TSort(a 4)|variable_case=>unary TVar(a 4)
 |product_case=>binary TPi(a 4)(a 5)|lambda_case=>binary TLam(a 4)(a 6)
 |application_case=>binary TApp(a 6)(a 7)|conversion_case=>a 4 end.
Definition inputs G X K k d op (a b:env):Type:=
 let at_cut n i:=derives G(edge X K n d(a i)(b i)) in
 match op with
 |sort_case|variable_case=>derives G(edge X K k d(subject op a)(subject op b))
 |product_case=>(at_cut k 4*at_cut(Succ k)5)%type
 |lambda_case=>(at_cut k 4*at_cut(Succ k)6)%type
 |application_case=>(at_cut k 6*at_cut k 7)%type
 |conversion_case=>at_cut k 4 end.
Theorem from_parent G X R m K k d op a b (M:derives G(graph X R m K))
 (parent:derives G(edge X K k d(subject op a)(subject op b))):inputs G X K k d op a b.
Proof.
 destruct op;try exact parent.
 - pose(h:=named G PiNode X R m K k d _ _ _ _ M parent);constructor;[exact(and_left _ _ _ h)|exact(and_right _ _ _ h)].
 - pose(h:=named G LamNode X R m K k d _ _ _ _ M parent);constructor;[exact(and_left _ _ _ h)|exact(and_right _ _ _ h)].
 - pose(h:=named G AppNode X R m K k d _ _ _ _ M parent);constructor;[exact(and_left _ _ _ h)|exact(and_right _ _ _ h)].
Qed.
Print Assumptions named.
Print Assumptions from_parent.
