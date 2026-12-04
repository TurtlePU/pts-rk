(** Original substitution, including its numerical comparison and the
    evidence for the lifted replacement at every binder. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticClauseArguments ArithmeticHornCases ArithmeticSourceModelWitnesses
 ArithmeticGroundHornSyntax ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Inductive step:=copy (var:bool)|hit|above|fork(q:mode).
Definition graph W R k u x y:=fact R(Succ W)Substitute[k;u;x;y].
Definition source i (a:env):=match i with copy v=>unary(if v then TVar else TSort)(a 2)
 |hit|above=>unary TVar(a 2)|fork q=>binary(tag q)(a 2)(a 3) end.
Definition dest i (a:env):=match i with copy v=>unary(if v then TVar else TSort)(a 2)
 |hit=>a 1|above=>unary TVar(a 3)|fork q=>binary(tag q)(a 4)(a 5) end.
Definition lifted q (a:env):=a(match q with AppNode=>1|_=>6 end).
Definition parts G W R i (a:env):Type:=match i with
 |copy v=>(derives G(fact R(Succ W)Natural[a 2;a 3])*derives G(ArithmeticSubstitutionConstructors.condition v(a 0)(a 3)))%type
 |hit=>derives G(fact R(Succ W)Natural[a 2;a 0])
 |above=>(derives G(fact R(Succ W)Natural[a 2;Succ(a 4)])*derives G(fact R(Succ W)Natural[a 3;a 4])*derives G(Le(a 0)(a 4)))%type
 |fork q=>(derives G(ArithmeticSubstitutionBinaryConstructors.link q R(Succ W)(a 1)(lifted q a))*derives G(graph W R(a 0)(a 1)(a 2)(a 4))*
   derives G(graph W R(next q(a 0))(lifted q a)(a 3)(a 5)))%type end.
Lemma graph_ren W R k u x y f:rename_formula f(graph W R k u x y)=graph(rn f W)(rn f R)(rn f k)(rn f u)(rn f x)(rn f y).
Proof. unfold graph;rewrite fact_rename;reflexivity. Qed.
Definition instruction i:=match i with copy v=>ArithmeticSubstitutionConstructors.leaf_clause v|hit=>subst_selected|above=>subst_above|fork q=>ArithmeticSubstitutionBinaryConstructors.clause q end.
Lemma head_exact i:ArithmeticHornProofs.head(instruction i)=invoke Substitute[Var 0;Var 1;source i Var;dest i Var].
Proof. destruct i as [[|]| | |[| |]];reflexivity. Qed.
Theorem inspect G W R k u x y Z (M:derives G(model W R(Succ W)))(P:derives G(graph W R k u x y))
 (use:forall i J f a,mv G J f->derives J(Eq(a 0)(rn f k))->derives J(Eq(a 1)(rn f u))->
 derives J(Eq(source i a)(rn f x))->derives J(Eq(dest i a)(rn f y))->parts J(rn f W)(rn f R)i a->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticHornCases.checker;[|exact M|exact(and_left _ _ _ P)|exact(and_right _ _ _ P)].
 change(ArithmeticHornCases.branches [subst_sort;subst_below;subst_selected;subst_above;ArithmeticSubstitutionBinaryConstructors.clause PiNode;ArithmeticSubstitutionBinaryConstructors.clause LamNode;ArithmeticSubstitutionBinaryConstructors.clause AppNode]
 G W R(Succ W)(invoke Substitute[k;u;x;y])Z).
 assert(one:forall i,ArithmeticHornCases.branch(instruction i)G W R(Succ W)(invoke Substitute[k;u;x;y])Z).
 { intro i;unfold ArithmeticHornCases.branch.
   set(n:=ArithmeticClauseFormula.local_count(instruction i)).
   pose(E:=here(ArithmeticBoundedQuantifierBlocks.context n W G)
    (ArithmeticGroundHornSyntax.matrix(instruction i)R(Succ W)(invoke Substitute[k;u;x;y]))).
   eapply(use i _ _ Var (ArithmeticSourceModelWitnesses.under_block n G _ _));
   try first[exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 0(head_exact i)E)|
   exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 1(head_exact i)E)|
   exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 2(head_exact i)E)|
   exact(ArithmeticClauseArguments.argument _ _ _ _ _ _ _ 3(head_exact i)E)].
   destruct i as [[|]| | |q].
   all:try lazymatch goal with |-parts _ _ _ (fork ?q) _ =>
     pose(l:=ArithmeticSubstitutionBinaryConstructors.link_premise _ q _ _ _ E);pose(a:=ArithmeticSubstitutionBinaryConstructors.first_premise _ q _ _ _ E);
     pose(b:=ArithmeticSubstitutionBinaryConstructors.second_premise _ q _ _ _ E);destruct q;exact(l,a,b) end.
   all:cbn [parts];repeat split;first[apply eq_reflexivity|exact(and_left _ _ _ (ArithmeticClauseArguments.tests _ _ _ _ _ E))|
     lazymatch type of E with derives _ (ArithmeticGroundHornSyntax.matrix ?c _ _ ?call)=>
     lazymatch goal with |-derives _ (fact _ _ Natural ?xs)=>first[
       exact(ArithmeticClauseArguments.premise _ c R (Succ W) call 1 Natural xs ltac:(cbn;lia) eq_refl E)|
       exact(ArithmeticClauseArguments.premise _ c R (Succ W) call 2 Natural xs ltac:(cbn;lia) eq_refl E)] end end]. }
 repeat split;first[exact(one(copy false))|exact(one(copy true))|exact(one hit)|exact(one above)|
 exact(one(fork PiNode))|exact(one(fork LamNode))|exact(one(fork AppNode))|exact tt].
Qed.
Print Assumptions inspect.
