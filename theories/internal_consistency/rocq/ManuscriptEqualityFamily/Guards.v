(** Source scope and the two genuine cuts pay the guards of the new original
    rules, including the otherwise hidden cuts on the constant sort. *)
From Stdlib Require Import List Lia.
From ManuscriptEqualityFamily Require Plan Walk.
From ManuscriptFormationGraph Require RuleGraph CutCollect.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticSubstitutionConstructors
 ArithmeticBinaryConstructors ArithmeticContextConstructors ArithmeticScopeSerialization ArithmeticSubstitutionScope ArithmeticScopeCarrier
 ArithmeticSerializationBounds ArithmeticNumericConstructors ArithmeticModelCarrier ArithmeticCallSyntax
 ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation U:=(unary TSort).
Record source G W R (v:env):Type:=Source {
 depth:derives G(row W R Natural[v 0;v 2]);context:derives G(row W R Context[v 2;v 1]);
 next:derives G(row W R Natural[v 3;Succ(v 2)]);
 domain:derives G(row W R Scope[v 2;v 4]);body:derives G(row W R Scope[Succ(v 2);v 5]);
 arg:derives G(row W R Scope[v 2;v 6]);arg':derives G(row W R Scope[v 2;v 7]);
 dom_grade:derives G(row W R Natural[v 10;v 11]);grade:derives G(row W R Natural[v 12;v 13]);
 old_cut:derives G(row W R Substitute[Zero;v 6;v 5;v 8]);new_cut:derives G(row W R Substitute[Zero;v 7;v 5;v 9])
}.
Local Ltac price v fit qsize :=
 eapply transitive;[|exact qsize];
 match goal with |-derives ?ctx(Le ?term0 (Workspace.price ?w))=>
 let simplified:=eval cbn [ArithmeticScopeConstructors.leaf_tag ArithmeticSubstitutionConstructors.leaf_tag
   ArithmeticBinaryConstructors.tag] in term0 in
 let expr:=eval pattern v in simplified in
 lazymatch expr with ?tmpl ?wire=>exact(Workspace.pay ctx(tmpl Var)v w ltac:(vm_compute;lia)fit)end end.
Theorem build G W R e v (src:derives G(model W R(Succ W)))(inputs:source G W R v)
 (fund:derives G(CutCollect.available e))(fits:Workspace.small G v W)(space:le G(Workspace.price W)(e 7)):
 Walk.guards G e v.
Proof.
 destruct inputs as [nd ctx next scA scB su sv al gr old fresh].
 pose(target:=and_left _ _ _ fund).
 pose(syntax:=and_left _ _ _(and_right _ _ _(and_right _ _ _ fund))).
 pose(width:=transitive _ _ _ _ space(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G(e 7))syntax)).
 pose(wq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)width).
 pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact _ _ _ _ _ op xs wq src target).
 pose(u:=copy _ _ su);pose(v':=copy _ _ sv);pose(A:=copy _ _ scA);pose(B:=copy _ _ scB);pose(g:=copy _ _ gr).
 assert(serialize:le G(ArithmeticSerializationBounds.limit W)(e 5)).
 { pose proof(Workspace.pay G(ArithmeticSerializationBounds.limit(Var 0))(fun _=>W) W
   ltac:(vm_compute;lia)(fun _=>reflexive _ _))as bill;rewrite ArithmeticSerializationBounds.limit_subst in bill;exact(transitive _ _ _ _ bill width). }
 assert(cut_room:le G(ArithmeticScopeCarrier.scope_limit W)(e 5)).
 { pose proof(Workspace.pay G(ArithmeticScopeCarrier.scope_limit(Var 0))(fun _=>W) W
   ltac:(vm_compute;lia)(fun _=>reflexive _ _))as bill;rewrite ArithmeticScopeCarrier.scope_limit_subst in bill;exact(transitive _ _ _ _ bill width). }
 pose(T:=ArithmeticSubstitutionScope.scope_substitute _ _ _ _ _ _ _ _ _ _ cut_room src target(zero _ _)scB u old).
 pose(T':=ArithmeticSubstitutionScope.scope_substitute _ _ _ _ _ _ _ _ _ _ cut_room src target(zero _ _)scB v' fresh).
 pose(code:=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ src target serialize su).
 pose(code':=ArithmeticScopeSerialization.scope_code _ _ _ _ _ _ _ src target serialize sv).
 assert(ext:derives G(row(e 5)(e 6)Context[Succ(v 2);binary GExtend(v 1)(v 4)])).
 { apply ArithmeticContextConstructors.extension;[exact target|exact(copy _ _ ctx)|exact A|price v fits width]. }
 assert(nz:derives G(row(e 5)(e 6)Natural[nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact target|price v fits width]. }
 assert(S0:derives G(row(e 5)(e 6)Scope[v 2;U(v 12)])).
 { apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ _ target g(eq_reflexivity _ _));price v fits width. }
 assert(S1:derives G(row(e 5)(e 6)Scope[Succ(v 2);U(v 12)])).
 { apply(ArithmeticScopeConstructors.leaf _ false _ _ _ _ _ target g(eq_reflexivity _ _));price v fits width. }
 assert(fn:derives G(row(e 5)(e 6)Scope[v 2;Plan.fn v])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ target A B);price v fits width. }
 assert(pi:derives G(row(e 5)(e 6)Scope[v 2;binary TPi(v 4)(U(v 12))])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ target A S1);price v fits width. }
 assert(red:derives G(row(e 5)(e 6)Scope[v 2;Plan.red v(v 6)])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ target fn u);price v fits width. }
 assert(red':derives G(row(e 5)(e 6)Scope[v 2;Plan.red v(v 7)])).
 { apply(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ target fn v');price v fits width. }
 assert(stable:derives G(row(e 5)(e 6)Substitute[Zero;v 6;U(v 12);U(v 12)])).
 { apply(ArithmeticSubstitutionConstructors.copy _ false _ _ _ _ _ _ target code g(eq_reflexivity _ _));price v fits width. }
 assert(stable':derives G(row(e 5)(e 6)Substitute[Zero;v 7;U(v 12);U(v 12)])).
 { apply(ArithmeticSubstitutionConstructors.copy _ false _ _ _ _ _ _ target code' g(eq_reflexivity _ _));price v fits width. }
 intro s;destruct s;unfold RuleGraph.guard;
 cbn [Plan.op RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_extend
  ArithmeticCheckerRules.rule_sort ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_reflexivity
  ArithmeticCheckerRules.rule_symmetry ArithmeticCheckerRules.rule_application_equality ArithmeticCheckerRules.rule_beta
  ArithmeticCheckerRules.rule_transitivity make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term Plan.regs Plan.fields nth].
 all:repeat first[assumption|solve[apply copy;assumption]|apply eq_reflexivity|apply and_intro].
Qed.
Print Assumptions build.
