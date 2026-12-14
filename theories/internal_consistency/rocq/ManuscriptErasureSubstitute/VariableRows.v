(** The three actual variable branches at any cutoff. Full and erased
    substitutions may have different operands. Both use the predecessor
    read from the full substitution when the variable lies above the cut. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticCallArguments ArithmeticArgumentPruning
 ArithmeticSubstitutionVariableValues ArithmeticTermTowerBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureScope Require Six.
From ManuscriptErasureSubstitute Require Import RawWrites VariableView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition var_row G W R V H n a i (M:derives G(TypingProgram.model V R(Succ W)H))(price:derives G(Le(Workspace.price W)V))
 (depth:derives G(Le n W))(num:derives G(original W R Natural[a;i]))(guard:derives G(Le(Succ i)n)):
 derives G(erases V H n(var a)(var a)).
Proof.
 eapply(Six.variable _ _ _ _ _ _ _ _ _ M);[|exact price|exact num|exact guard].
 intros [|[|[|j]]];cbn [Six.slots nth].
 - exact depth.
 - exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 0 num)).
 - exact(ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ _ _ 1 num)).
 - destruct j;apply zero.
Qed.
Theorem map G W R V H n k u w a i x y
 (raw:derives G(model W R(Succ W)))(six:derives G(TypingProgram.model V R(Succ W)H))(price:derives G(Le(Workspace.price W)V))
 (depth:derives G(Le n W))(kn:derives G(Le k n))(scope:derives G(Le i n))(num:derives G(original W R Natural[a;i]))
 (arg:derives G(erases V H n u w))(full:derives G(sub W R k u(var a)x))(erased:derives G(sub W R k w(var a)y)):
 derives G(erases V H n x y).
Proof.
 eapply(VariableView.cases _ _ _ _ _ _ _ _ _ raw num full).
 all:intros J f mv;rewrite erases_ren;pose proof(mv _ raw)as m;rewrite model_rename in m;
 pose proof(mv _ six)as s;rewrite model_ren in s;pose proof(mv _ price)as p;cbn [rename_formula]in p;unfold Workspace.price in p;rewrite ArithmeticTermTowerBounds.iterate_rename in p;
 pose proof(mv _ num)as d;pose proof(mv _ full)as e;pose proof(mv _ erased)as r;
 unfold sub,original in e,r;unfold original in d;rewrite fact_rename in e,r,d;cbn [List.map] in e,r,d;unfold var in e,r;rewrite ArithmeticArgumentPruning.unary_rename in e,r.
 - intro lo;pose(vr:=var_row _ _ _ _ _ _ _ _ s p (mv _ depth)d (transitive _ _ _ _ lo(mv _ kn))).
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity| | |exact vr].
   all:apply ArithmeticEquality.symmetry;
   eapply ArithmeticSubstitutionVariableValues.below_value;[exact m|exact d|exact lo|first[exact e|exact r]].
 - intro eq;pose proof(mv _ arg)as ar;rewrite erases_ren in ar.
   assert(digit:derives J(original(rn f W)(rn f R)Natural[rn f a;rn f k]))by(eapply two_equal;[apply eq_reflexivity|exact eq|exact d]).
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity| | |exact ar].
   all:apply ArithmeticEquality.symmetry;
   eapply ArithmeticSubstitutionVariableValues.selected_value;[exact m|exact digit|first[exact e|exact r]].
 - intros b j eq higher pred.
   pose(gd:=left_equality _ _ _ _ (ArithmeticEquality.symmetry _ _ _ eq)(mv _ scope)).
   pose(vr:=var_row _ _ _ _ _ _ _ _ s p(mv _ depth)pred gd).
   assert(digit:derives J(original(rn f W)(rn f R)Natural[rn f a;Succ j]))by(eapply two_equal;[apply eq_reflexivity|exact(ArithmeticEquality.symmetry _ _ _ eq)|exact d]).
   eapply ArithmeticCallArguments.three_equal;[apply eq_reflexivity| | |exact vr].
   all:apply ArithmeticEquality.symmetry;
   eapply ArithmeticSubstitutionVariableValues.above_value;[exact m|exact digit|exact pred|exact higher|first[exact e|exact r]].
Qed.
Print Assumptions map.
