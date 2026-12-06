(** Eliminate an original Shift into its actual leaves or its two
    recursively shifted children. The local cutoff is retained. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticClauseArguments ArithmeticHornCases ArithmeticSourceModelWitnesses
 ArithmeticGroundHornSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Inductive step:=leaf (tag:bool) (bumped:bool) | fork (node:mode).
Definition graph W R k x y:=fact R(Succ W)Shift[k;x;y].
Definition source i (a:env):=match i with
 |leaf v _=>unary(if v then TVar else TSort)(a 1)
 |fork q=>binary(tag q)(a 1)(a 2) end.
Definition dest i (a:env):=match i with
 |leaf v changed=>unary(if v then TVar else TSort)(a(if changed then 3 else 1))
 |fork q=>binary(tag q)(a 3)(a 4) end.
Definition subs G W R i (a:env):Type:=match i with leaf _ changed=>derives G(fact R(Succ W) Natural [a(if changed then 3 else 1);if changed then Succ(a 2) else a 2])
 |fork q=>(derives G(graph W R(a 0)(a 1)(a 3))*derives G(graph W R(next q(a 0))(a 2)(a 4)))%type end.
Lemma graph_ren W R k x y f:rename_formula f(graph W R k x y)=graph(rn f W)(rn f R)(rn f k)(rn f x)(rn f y).
Proof. unfold graph;rewrite fact_rename;reflexivity. Qed.
Theorem inspect G W R k x y Z (M:derives G(model W R(Succ W)))(P:derives G(graph W R k x y))
 (use:forall i J f a,mv G J f->derives J(Eq(a 0)(rn f k))->derives J(Eq(source i a)(rn f x))->
   derives J(Eq(dest i a)(rn f y))->subs J(rn f W)(rn f R)i a->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticHornCases.checker;[|exact M|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)].
 change(ArithmeticHornCases.branches [shift_sort;shift_below;shift_above;clause PiNode;clause LamNode;clause AppNode]
   G W R(Succ W)(invoke Shift[k;x;y])Z).
 assert(case_leaf:forall (v changed:bool) c j,
 j<length(ArithmeticHornProofs.premises c)->
 nth j(ArithmeticHornProofs.premises c)Zero=invoke Natural[Var(if changed then 3 else 1);if changed then Succ(Var 2) else Var 2]->
 ArithmeticHornProofs.head c=invoke Shift[Var 0;source(leaf v changed)Var;dest(leaf v changed)Var]->
 ArithmeticHornCases.branch c G W R(Succ W)(invoke Shift[k;x;y])Z).
 { intros v changed c j len pos head;unfold ArithmeticHornCases.branch.
   set(n:=ArithmeticClauseFormula.local_count c).
   pose(E:=here(ArithmeticBoundedQuantifierBlocks.context n W G)
    (ArithmeticGroundHornSyntax.matrix c R(Succ W)(invoke Shift[k;x;y]))).
   apply(use (leaf v changed) _ _ Var (ArithmeticSourceModelWitnesses.under_block n G _ _));
   first[exact(ArithmeticClauseArguments.argument _ c _ _ _ _ _ 0 head E)|
   exact(ArithmeticClauseArguments.argument _ c _ _ _ _ _ 1 head E)|
   exact(ArithmeticClauseArguments.argument _ c _ _ _ _ _ 2 head E)|exact(ArithmeticClauseArguments.premise _ c _ _ _ j Natural _ len pos E)]. }
 assert(case_node:forall q,ArithmeticHornCases.branch(clause q)G W R(Succ W)(invoke Shift[k;x;y])Z).
 { intro q;unfold ArithmeticHornCases.branch;set(n:=ArithmeticClauseFormula.local_count(clause q)).
   pose(E:=here(ArithmeticBoundedQuantifierBlocks.context n W G)
    (ArithmeticGroundHornSyntax.matrix(clause q)R(Succ W)(invoke Shift[k;x;y]))).
   apply(use (fork q) _ _ Var (ArithmeticSourceModelWitnesses.under_block n G _ _));
   first[exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 0 (head_exact q) E)|
   exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 1 (head_exact q) E)|
   exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 2 (head_exact q) E)|
   pose(l:=first_premise _ q _ _ _ E);pose(r:=second_premise _ q _ _ _ E);destruct q;exact(l,r)]. }
 repeat split;first[eapply(case_leaf false false shift_sort 0);cbn;lia || reflexivity|
  eapply(case_leaf true false shift_below 0);cbn;lia || reflexivity|eapply(case_leaf true true shift_above 1);cbn;lia || reflexivity|apply case_node|exact tt].
Qed.
Print Assumptions inspect.
