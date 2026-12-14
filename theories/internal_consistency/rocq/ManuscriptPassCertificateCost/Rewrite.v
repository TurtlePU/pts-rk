(** A cost trace on serialized pairs. The raw and selected leaves record the
    two possible sources of an inserted field. Each child may use a lifted
    copy of the operand. The trace checks its square bound at that edge. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticHornProofs ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticRelativeHornConstruction ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticFiniteLeastRelation ArithmeticSourceModelWitnesses ArithmeticPairSquaring ArithmeticCallSyntax.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Import PassRows.
From ManuscriptPassCertificateCost Require Import Physical.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation less:=ArithmeticHornProofs.LessEq. Local Abbreviation sq:=ArithmeticPairSquaring.square.
Inductive action:=unchanged|payload|selected|fork.
Definition output k (v:env):=let B:=v 0 in let z:=v 1 in
 match k with unchanged=>[B;z;v 2;v 2]|payload=>[B;z;v 2;v 3]|selected=>[B;z;v 2;z]
 |fork=>[B;z;pair_term(v 2)(v 3);pair_term(v 4)(v 5)]end.
Definition kids k (v:env):list(list term):=match k with
 |fork=>[[v 0;v 6;v 2;v 4];[v 0;v 7;v 3;v 5]]|_=>[]end.
Definition tests k (v:env):=match k with payload=>[less(v 3)(v 0)]
 |fork=>[less(v 6)(sq(v 1));less(v 7)(sq(v 1))]|_=>[]end.
Definition guards k (v:env):=match k with payload=>Le(v 3)(v 0)
 |fork=>And(Le(v 6)(sq(v 1)))(Le(v 7)(sq(v 1)))|_=>Eq Zero Zero end.
Definition rule k:=Rule(make Code(output k Var)(map(invoke Code)(kids k Var))(tests k Var))(length(kids k Var)).
Definition program:=map rule[unchanged;payload;selected;fork].
Definition table V H:=ArithmeticPositiveClosureSyntax.least(operator program(shift_term V)(shift_term Zero)(shift_term Zero))H(Succ V).
Definition row V H B z x y:=fact H(Succ V)Code[B;z;x;y].
Definition arity k:=match k with unchanged|selected=>3|payload=>4|fork=>8 end.
Definition slot k:=match k with unchanged=>0|payload=>1|selected=>2|fork=>3 end.
Lemma build G V:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ V))(table(shift_term V)(Var 0))).
Proof. pose proof(ArithmeticFiniteLeastRelation.construct_least G(operator program(shift_term V)(shift_term Zero)(shift_term Zero))
 (Succ V)(operator_bounded _ _ _ _))as p;unfold ArithmeticPositiveActions.insert in p;rewrite ArithmeticRelativeHornActions.operator_rename in p;exact p. Qed.
Lemma table_ren V H f:rename_formula f(table V H)=table(rename_term f V)(rename_term f H).
Proof. unfold table;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Lemma table_sub V H f:subst_formula f(table V H)=table(subst_term f V)(subst_term f H).
Proof. unfold table;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma install G V H k a (M:derives G(table V H))(regs:forall i,i<arity k->derives G(Le(a i)V))
 (children:forall i xs,nth_error(kids k a)i=Some xs->derives G(fact H(Succ V)Code xs))
 (ok:derives G(guards k a))(addr:derives G(Le(invoke Code(output k a))V)):derives G(fact H(Succ V)Code(output k a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program(rule k)(slot k)V Zero Zero H(Succ V)a).
 - destruct k;reflexivity.
 - exact M.
 - destruct k;exact regs.
 - destruct k;apply eq_reflexivity.
 - destruct k;cbn [guards] in ok;first[exact ok|exact(and_intro _ _ _ ok(eq_reflexivity _ _))|
     exact(and_intro _ _ _(and_left _ _ _ ok)(and_intro _ _ _(and_right _ _ _ ok)(eq_reflexivity _ _)))].
 - destruct k;try apply eq_reflexivity;exact(CostProgram.values G V H
    [(Code,[a 0;a 6;a 2;a 4]);(Code,[a 0;a 7;a 3;a 5])]
    (children 0 _ eq_refl,(children 1 _ eq_refl,tt))).
 - destruct k;apply eq_reflexivity.
 - apply ArithmeticSuccessorDeductions.successor_monotone,addr.
Qed.
Lemma inner k:recursive(rule k)=map(invoke Code)(kids k Var).
Proof. destruct k;reflexivity. Qed.
Lemma view G V H B z x y Z (M:derives G(table V H))(P:derives G(row V H B z x y))
 (use:forall k J f a,mv G J f->
 (forall i,derives J(Eq(nth i(output k a)Zero)(rename_term f(nth i[B;z;x;y]Zero))))->
 derives J(guards k a)->(forall i xs,nth_error(kids k a)i=Some xs->derives J(fact(rename_term f H)(Succ(rename_term f V))Code xs))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticRelativeHornCases.run;[|eapply ArithmeticRelativeHornCases.member_instance;
 [exact M|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)]].
 assert(one:forall k,ArithmeticRelativeHornCases.branch(rule k)G V Zero Zero H(Succ V)(invoke Code[B;z;x;y])Z).
 { intro k;unfold ArithmeticRelativeHornCases.branch;set(r:=rule k);set(n:=ArithmeticClauseFormula.local_count(body r)).
   pose(D:=here(ArithmeticBoundedQuantifierBlocks.context n V G)(ArithmeticRelativeHornActions.matrix r Zero Zero H(Succ V)(invoke Code[B;z;x;y]))).
   apply(use k _ (fun j=>n+j) Var (ArithmeticSourceModelWitnesses.under_block n G V _)).
   - intro i;exact(ArithmeticRelativeHornArguments.argument _ r Zero Zero H(Succ V)Code(output k Var)[B;z;x;y] i eq_refl D).
   - pose proof(ArithmeticRelativeHornArguments.tests _ _ _ _ _ _ _ D)as t.
     destruct k;first[apply eq_reflexivity|exact(and_left _ _ _ t)|exact(and_intro _ _ _(and_left _ _ _ t)(and_left _ _ _(and_right _ _ _ t)))].
   - intros i xs member;eapply(ArithmeticRelativeHornArguments.recursive_premise _ r Zero Zero H(Succ V) _ i Code xs);
     [unfold r;rewrite inner,map_length;eapply nth_error_Some;rewrite member;discriminate|
      unfold r;rewrite inner;eapply nth_error_nth;rewrite nth_error_map,member;reflexivity|exact D]. }
 exact(one unchanged,(one payload,(one selected,(one fork,tt)))).
Qed.
Print Assumptions install.
Print Assumptions view.
