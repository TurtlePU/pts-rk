From Stdlib Require Import List Lia.
From ManuscriptChangedDomain Require Plan.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticContextConstructors ArithmeticScopeConstructors ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Record source G W R (v:env):Type:=Source {
 depth:derives G(row W R Natural[v 0;v 2]);context:derives G(row W R Context[v 2;v 1]);
 next:derives G(row W R Natural[v 3;Succ(v 2)]);
 dom:derives G(row W R Scope[v 2;v 4]);dom':derives G(row W R Scope[v 2;v 5]);
 family:derives G(row W R Scope[Succ(v 2);v 6]);family':derives G(row W R Scope[Succ(v 2);v 7]);
 operand:derives G(row W R Scope[Succ(v 2);v 9]);
 alpha:derives G(row W R Natural[v 10;v 12]);beta:derives G(row W R Natural[v 11;v 13]);
 grade:derives G(row W R Natural[v 14;v 15]);maximum:derives G(row W R Maximum[Succ(v 12);v 13;v 15])
}.
Definition ready G Q S v:=forall step,derives G(RuleGraph.guard Q S(Plan.op step)(Plan.regs step v)).
Local Ltac pay v small room:=
 eapply ArithmeticOrderDeductions.transitive;[|exact room];
 match goal with |-derives ?ctx(Le ?x (Workspace.price ?b))=>
 let t:=eval cbn [ArithmeticScopeConstructors.leaf_tag ArithmeticBinaryConstructors.tag] in x in
 let p:=eval pattern v in t in lazymatch p with ?shape ?wire=>exact(Workspace.pay ctx(shape Var)v b ltac:(vm_compute;lia)small)end end.
Theorem build G Q S z v (raw:derives G(model Q S(Succ Q)))(input:source G Q S v)
 (small:Workspace.small G v z)(room:derives G(Le(Workspace.price z)Q)):ready G Q S v.
Proof.
 destruct input as [d ctx sn A A' B B' t' alpha beta grade maximum].
 assert(cx:derives G(row Q S Context[Succ(v 2);ext(v 1)(v 4)])).
 { apply ArithmeticContextConstructors.extension;[exact raw|exact ctx|exact A|pay v small room]. }
 assert(sb:derives G(row Q S Scope[Succ(v 2);U(v 11)])).
 { apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ _ raw beta(eq_reflexivity _ _));pay v small room. }
 assert(sg:derives G(row Q S Scope[v 2;U(v 14)])).
 { apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ _ raw grade(eq_reflexivity _ _));pay v small room. }
 assert(left:derives G(row Q S Scope[v 2;pi(v 4)(v 6)])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ raw A B);pay v small room. }
 assert(right:derives G(row Q S Scope[v 2;pi(v 5)(v 6)])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ raw A' B);pay v small room. }
 assert(term':derives G(row Q S Scope[v 2;lam(v 5)(v 9)])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ raw A' t');pay v small room. }
 intros step;destruct step;unfold RuleGraph.guard;
 cbn [Plan.op RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_sort
 ArithmeticCheckerRules.rule_product ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_reflexivity
 ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_symmetry ArithmeticCheckerRules.rule_conversion
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term Plan.regs Plan.fields nth].
 all:repeat first[assumption|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions build.
