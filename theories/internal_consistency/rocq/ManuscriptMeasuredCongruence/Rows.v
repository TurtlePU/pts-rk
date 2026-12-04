(** Original registers and guards of applications, argument symmetry and
    right endpoint conversion inside a physical rule-14 occurrence. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticFactTransport ArithmeticCallSyntax ArithmeticArgumentPruning.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ap:=(binary TApp).
Local Abbreviation U:=(unary TSort).
Definition op (a:env)(right:bool):=if right then a 7 else a 6.
Definition arg (a:env)(right:bool):=if right then a 9 else a 8.
Definition call (a:env)(right:bool):=ap(op a right)(arg a right).
Definition app (a:env)(right:bool)Y i:=nth i[a 0;a 1;a 2;Zero;a 4;a 5;op a right;arg a right;Y]Zero.
Definition rev (a:env)i:=nth i[a 0;a 1;a 2;Zero;a 8;a 9;a 4]Zero.
Definition cast (a:env)Y g j i:=nth i[a 0;a 1;a 2;Zero;call a true;Y;a 10;g;j]Zero.
Definition src W R a:=RuleGraph.guard W R RuleGraph.application_eq a.
Definition sub W R u B Y:=row W R Substitute[Zero;u;B;Y].
Local Ltac open_guards k cl h:=unfold src,RuleGraph.guard in h;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules cl make
  ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Local Ltac write_guards k cl:=unfold RuleGraph.guard;
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules cl make
  ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn [map subst_term].
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)| let r:=constr:(and_right _ _ _ h)in pull r].
Local Ltac split_guards h:=repeat first[assumption|pull h|apply eq_reflexivity|apply and_intro].

Lemma old_cut G W R a (gd:derives G(src W R a)):derives G(sub W R(a 8)(a 5)(a 10)).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd;pull gd. Qed.
Lemma scope_arg G W R a r (gd:derives G(src W R a)):derives G(row W R Scope[a 2;arg a r]).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd;destruct r;pull gd. Qed.
Lemma scope_op G W R a r (gd:derives G(src W R a)):derives G(row W R Scope[a 2;op a r]).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd;destruct r;pull gd. Qed.
Lemma domain G W R a (gd:derives G(src W R a)):derives G(row W R Scope[a 2;a 4]).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd;pull gd. Qed.
Lemma bounded G W R a (gd:derives G(src W R a)):forall i,i<11->i<>3->le G(a i)W.
Proof.
 pose(F:=old_cut _ _ _ _ gd). pose(ol:=scope_op _ _ _ _ false gd). pose(opr:=scope_op _ _ _ _ true gd).
 pose(ul:=scope_arg _ _ _ _ false gd). pose(ur:=scope_arg _ _ _ _ true gd). pose(A:=domain _ _ _ _ gd).
 clearbody F ol opr ul ur A.
 open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd.
 assert(N:derives G(row W R Natural[a 0;a 2]))by(pull gd).
 assert(C:derives G(row W R Context[a 2;a 1]))by(pull gd).
 intros [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]] size non;try lia.
 all:first[exact(Workspace.field _ _ _ _ _ 0 N)|exact(Workspace.field _ _ _ _ _ 1 N)|
 exact(Workspace.field _ _ _ _ _ 1 C)|exact(Workspace.field _ _ _ _ _ 1 A)|
 exact(Workspace.field _ _ _ _ _ 2 F)|exact(Workspace.field _ _ _ _ _ 3 F)|
 exact(Workspace.field _ _ _ _ _ 1 ol)|exact(Workspace.field _ _ _ _ _ 1 opr)|
 exact(Workspace.field _ _ _ _ _ 1 ul)|exact(Workspace.field _ _ _ _ _ 1 ur)].
Qed.
Lemma application G W R a r Y (gd:derives G(src W R a))(cut:derives G(sub W R(arg a r)(a 5)Y)):
 derives G(RuleGraph.guard W R RuleGraph.application(app a r Y)).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd.
 write_guards RuleGraph.application ArithmeticCheckerRules.rule_application;destruct r;split_guards gd. Qed.
Lemma symmetry G W R a (gd:derives G(src W R a)):derives G(RuleGraph.guard W R RuleGraph.symmetry(rev a)).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd.
 write_guards RuleGraph.symmetry ArithmeticCheckerRules.rule_symmetry;split_guards gd. Qed.
Lemma conversion G W R a Y g j (gd:derives G(src W R a))
 (s:derives G(row W R Scope[a 2;call a true]))(l:derives G(row W R Scope[a 2;Y]))
 (r:derives G(row W R Scope[a 2;a 10]))(n:derives G(row W R Natural[g;j])):
 derives G(RuleGraph.guard W R RuleGraph.conversion(cast a Y g j)).
Proof. open_guards RuleGraph.application_eq ArithmeticCheckerRules.rule_application_equality gd.
 write_guards RuleGraph.conversion ArithmeticCheckerRules.rule_conversion;split_guards gd. Qed.
