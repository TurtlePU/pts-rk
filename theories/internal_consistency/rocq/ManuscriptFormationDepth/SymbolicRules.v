(** Original context extension and sort formation with the physical depth of
    their actual premise. The same premise variable occurs in the original
    Tree and in the depth row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticGroundClauseConstruction ArithmeticTermTowerBounds
 ArithmeticScopeConstructors ArithmeticHornInstanceSyntax ArithmeticCheckerRules ArithmeticCheckerProgram
 ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerFacts.
From ManuscriptObservationCost Require Import CostProgram.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth DepthView Construct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rr W R:= (fact R(Succ W)).
Definition get (xs:list term) i:=nth i xs Zero.
Inductive step:=extend|sort.
(** 0 = encoded context length, 1 = context, 2 = length, 3 = its successor code,
    4 = annotation or sort index code, 5 = formation grade or index value,
    6 = formation grade value, 7 = original premise proof, 8 = premise height. *)
Definition regs s (a:env):=match s with
 |extend=>[a 0;a 1;a 2;a 3;a 4;a 5;a 6]
 |sort=>[a 0;a 1;a 2;Zero;a 4;a 5] end.
Definition key s (a:env):=match s with
 |extend=>pair_term(nc 1)(codes[a 0;a 1;a 4;a 5])
 |sort=>pair_term(nc 2)(codes[a 0;a 1;a 4]) end.
Definition subject s (a:env):=match s with
 |extend=>cj(a 3)(binary GExtend (a 1)(a 4))
 |sort=>tj(a 0)(a 1)(unary TSort(a 4))(unary TSort(nc 0)) end.
Definition premise s (a:env):=match s with
 |extend=>tj(a 0)(a 1)(a 4)(unary TSort(a 5))
 |sort=>cj(a 0)(a 1) end.
Definition guards s (a:env):list query:=match s with
 |extend=>[(Natural,[a 0;a 2]);(Context,[a 2;a 1]);(Scope,[a 2;a 4]);(Natural,[a 5;a 6]);(Natural,[a 3;Succ(a 2)])]
 |sort=>[(Natural,[a 0;a 2]);(Context,[a 2;a 1]);(Natural,[a 4;a 5])] end.
Definition root s (a:env):=pair_term(subject s a)(pair_term(key s a)(codes[a 7])).
Local Abbreviation paid W R V H s a:=(And (rr W R Tree[root s a;subject s a])(Depth.tree V H(root s a)(Succ(a 8)))).
Local Ltac budget a small room term0:=
 eapply transitive;[exact(Workspace.pay _ term0 a _ ltac:(vm_compute;lia) small)|exact room].
Local Ltac pay_regs a small room ls:=
 let rec go xs:=lazymatch xs with
 |[]=>intros [|i] _;apply zero
 |?x::?rest=>intros [|i] hi;[budget a small room x|revert i hi;go rest]
 end in go ls.
Local Opaque model Depth.model.
Local Ltac original cl slot registers tmpl a small room model0 rows:=
 eapply(ArithmeticGroundClauseConstruction.original_instance _ cl slot _ _ (get registers));
 [reflexivity|exact model0| |apply eq_reflexivity|apply eq_reflexivity|exact rows|budget a small room tmpl].
Lemma rule_row G W R B s (a:env)(M:derives G(model W R(Succ W)))(small:Workspace.small G a B)
 (room:derives G(Le(Workspace.price B)W))(rows:CostProgram.facts G W R(guards s a)):
 derives G(rr W R Rule[key s a;subject s a;codes[premise s a]]).
Proof.
 pose proof(CostProgram.values _ _ _ _ rows) as paid_rows;destruct s.
 - original ArithmeticCheckerRules.rule_extend 66 (regs extend a)
    (invoke Rule[key extend Var;subject extend Var;codes[premise extend Var]]) a small room M paid_rows.
   pay_regs a small room [Var 0;Var 1;Var 2;Var 3;Var 4;Var 5;Var 6].
 - original ArithmeticCheckerRules.rule_sort 67 (regs sort a)
    (invoke Rule[key sort Var;subject sort Var;codes[premise sort Var]]) a small room M paid_rows.
   pay_regs a small room [Var 0;Var 1;Var 2;Zero;Var 4;Var 5].
Qed.
