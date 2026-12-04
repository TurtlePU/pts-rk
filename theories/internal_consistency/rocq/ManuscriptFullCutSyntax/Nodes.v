(** Write the full Substitute row. Only the product's full wire stores
    ranks: its domain is an application of the rank decoration to the
    domain full. Lambda's rank pair occurs in its marks. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticIndexBump.
From ManuscriptFullCutSyntax Require Bank Leaves.
From ManuscriptFormationGraph Require TaggedReplay.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptShiftNodes Require Node Edges.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors SubjectTags.
Local Abbreviation num X P a i:=(fact P(Succ X)Natural[a;i]).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition numbers G X P op (a b:env):Type:=match op with
 |sort_case=>derives G(num X P(a 4)(a 5))
 |variable_case=>(derives G(num X P(a 4)(a 5))*derives G(num X P(b 4)(b 5)))%type
 |product_case=>Edges.numbers G X P product_case a|_=>unit end.
Definition ranks G op (a b:env):Type:=match op with
 |sort_case=>derives G(Eq(a 4)(b 4))|product_case=>Edges.ranks G product_case a b|_=>unit end.
Definition children G X P k u ub op (a b l r:env):Type:=match op with
 |sort_case=>unit
 |variable_case=>derives G(ArithmeticIndexBump.bump k(b 5)(a 5))
 |product_case|lambda_case=>(derives G(Bank.lift X P u ub)*
      (derives G(Bank.cut X P k u(l 0)(r 0))*derives G(Bank.cut X P(Succ k)ub(l 2)(r 2))))%type
 |application_case=>(derives G(Bank.cut X P k u(l 0)(r 0))*derives G(Bank.cut X P k u(l 2)(r 2)))%type
 |conversion_case=>derives G(Bank.cut X P k u(l 0)(r 0)) end.

Local Ltac part h:=first[exact h|lazymatch type of h with derives ?G(Le(binary ?t ?a ?b)?z)=>
 first[let l:=constr:(transitive G a _ z(ArithmeticCallBounds.forget_successor _ _ _(first_bound G t a b))h)in part l|
 let r:=constr:(transitive G b _ z(ArithmeticCallBounds.forget_successor _ _ _(second_bound G t a b))h)in part r]end].
Theorem decoration G B X P k u a b c e i j (bank:Bank.frame G B X P k u)
 (old:le G(SubjectTags.grades a b)B)(new:le G(SubjectTags.grades c e)B)
 (na:derives G(num X P a i))(nb:derives G(num X P b j))(ac:derives G(Eq a c))(be:derives G(Eq b e)):
 derives G(Bank.cut X P k u(SubjectTags.grades a b)(SubjectTags.grades c e)).
Proof.
 unfold SubjectTags.grades in old,new|-*.
 apply(Bank.join _ _ _ _ _ _ AppNode u _ _ _ _ bank old new(eq_reflexivity _ _)).
 - exact(Leaves.sort G B X P k u a c i bank ltac:(part old)na ac).
 - exact(Leaves.sort G B X P k u b e j bank ltac:(part old)nb be).
Qed.

Theorem full G B X P k u ub op a b l r (bank:Bank.frame G B X P k u)
 (old:le G(Node.full op a l)B)(new:le G(Node.full op b r)B)
 (ns:numbers G X P op a b)(rs:ranks G op a b)(ih:children G X P k u ub op a b l r):
 derives G(Bank.cut X P k u(Node.full op a l)(Node.full op b r)).
Proof.
 destruct op;cbn [Node.full TaggedReplay.full]in old,new|-*.
 - exact(Leaves.sort _ _ _ _ _ _ _ _ _ bank old ns rs).
 - exact(Leaves.survivor _ _ _ _ _ _ _ _ _ _ bank old new(fst ns)(snd ns)ih).
 - apply(Bank.join _ _ _ _ _ _ PiNode ub _ _ _ _ bank old new(fst ih));[|exact(snd(snd ih))].
   apply(Bank.join _ _ _ _ _ _ AppNode u (SubjectTags.grades(a 6)(a 7))(l 0)
     (SubjectTags.grades(b 6)(b 7))(r 0)bank ltac:(part old)ltac:(part new)(eq_reflexivity _ _));[|exact(fst(snd ih))].
   exact(decoration G B X P k u (a 6)(a 7)(b 6)(b 7)(a 8)(a 9)bank ltac:(part old)ltac:(part new)
    (fst ns)(snd ns)(fst rs)(snd rs)).
 - exact(Bank.join _ _ _ _ _ _ LamNode ub _ _ _ _ bank old new(fst ih)(fst(snd ih))(snd(snd ih))).
 - exact(Bank.join _ _ _ _ _ _ AppNode u _ _ _ _ bank old new(eq_reflexivity _ _)(fst ih)(snd ih)).
 - exact ih.
Qed.
Print Assumptions decoration.
Print Assumptions full.
