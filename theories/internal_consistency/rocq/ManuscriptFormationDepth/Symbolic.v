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
From ManuscriptFormationDepth Require Import SymbolicRules.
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
Theorem construct G W R V H B s (a:env)
 (M:derives G(model W R(Succ W)))(D:derives G(Depth.model V H))(small:Workspace.small G a B)
 (raw_room:derives G(Le(Workspace.price B)W))(height_room:derives G(Le(Workspace.price(Workspace.price B))V))
 (rows:CostProgram.facts G W R(guards s a))
 (p:derives G(rr W R Tree[a 7;premise s a]))(d:derives G(Depth.tree V H(a 7)(a 8))):
 derives G(paid W R V H s a).
Proof.
 pose proof(rule_row _ _ _ _ _ _ M small raw_room rows)as rule.
 pose proof(CostProgram.values G W R [] tt) as no_children.
 assert(nilrow:derives G(rr W R Children[codes [];codes []])).
 { original children_nil 1 (@nil term) (invoke Children[codes [];codes []]) a small raw_room M no_children.
   intros [|i] _;apply zero. }
 pose proof(CostProgram.values G W R [(Tree,[a 7;premise s a]);(Children,[codes [];codes []])] (p,(nilrow,tt))) as cons_children.
 assert(kids:derives G(rr W R Children[codes[a 7];codes[premise s a]])).
 { destruct s; lazymatch goal with |-context[premise ?k _] =>
   original children_cons 2 [a 7;codes [];premise k a;codes []]
    (invoke Children[codes[Var 7];codes[premise k Var]]) a small raw_room M cons_children;
   pay_regs a small raw_room [Var 7;codes [];premise k Var;codes []] end. }
 apply and_intro.
 - pose proof(CostProgram.values G W R [(Rule,[key s a;subject s a;codes[premise s a]]);
     (Children,[codes[a 7];codes[premise s a]])] (rule,(kids,tt)))as node_children.
   destruct s; lazymatch goal with |-context[root ?k _] =>
     original tree_node 0 [subject k a;key k a;codes[a 7];codes[premise k a]]
      (invoke Tree[root k Var;subject k Var]) a small raw_room M node_children;
     pay_regs a small raw_room [subject k Var;key k Var;codes[Var 7];codes[premise k Var]] end.
 - eapply(Construct.node _ _ _ _ _ _ _ _ D height_room).
   + exact(Workspace.pay _ (Succ(Var 8)) a _ ltac:(vm_compute;lia) small).
   + destruct s;[exact(Workspace.pay _ (root extend Var) a _ ltac:(vm_compute;lia) small)|
                 exact(Workspace.pay _ (root sort Var) a _ ltac:(vm_compute;lia) small)].
   + intros [|[|i]] q e;try discriminate. injection e as e;subst.
     eapply DepthView.put;[apply reflexive|exact d].
Qed.
Print Assumptions construct.
