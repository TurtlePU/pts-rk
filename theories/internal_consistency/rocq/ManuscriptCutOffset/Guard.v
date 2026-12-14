(** Both original substitution squares close in the physical receiving raw
    model. In particular the classifier/contractum scopes come from their
    old cutoff-zero cuts, even when the old rule does not store those scopes. *)
From Stdlib Require Import List.
From ManuscriptCutOffset Require Bank Actions.
From ManuscriptFormationGraph Require CutSpine CutAppOffset CutAppGuards RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticScopeCarrier ArithmeticSubstitutionScope
 ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax ArithmeticSuccessorDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation action e:= (CutSpine.act_term false e).
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Local Ltac open_rule h:=unfold RuleGraph.guard in h;
 cbn [CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h;cbn [map subst_term] in h.
Theorem weak G (beta:bool)(e a:env) v k amount d D ds A B t u U r
 (old:derives G(RuleGraph.guard(e 1)(e 2)(CutAppGuards.tag beta)a))(raw:derives G(model(e 1)(e 2)(Succ(e 1))))
 (bank:derives G(ArithmeticOffsetSubstitutionSetup.conditions(Actions.small e v)))(table:derives G(Actions.physical e))
 (depth:derives G(Le k(a 2)))(cap:derives G(Le amount(e 1)))
 (domain:derives G(action e k amount(a 4) A))(family:derives G(action e(Succ k)amount(a 5) B))
 (subject:derives G(action e(if beta then Succ k else k)amount(a 6) t))
 (arg:derives G(action e k amount(a 7) u))(classifier:derives G(action e k amount(CutAppGuards.output beta a) U))
 (contractum:derives G(if beta then action e k amount(a 13)r else Eq Zero Zero))
 (nat:derives G(row(e 5)(e 6)Natural[d;Add(a 2)amount]))(ctx:derives G(row(e 5)(e 6)Context[Add(a 2)amount;D]))
 (sn:derives G(if beta then row(e 5)(e 6)Natural[ds;Succ(Add(a 2)amount)] else Eq Zero Zero)):
 derives G(RuleGraph.guard(e 5)(e 6)(CutAppGuards.tag beta)(CutAppGuards.fresh beta a d D(Add(a 2)amount)ds A B t u U r)).
Proof.
 pose(P:=Actions.small e v);pose(base:=ArithmeticOffsetSubstitutionSetup.source_model G P bank).
 pose(room:=reflexive G(Bank.source(e 1))).
 pose(limit:=transitive _ _ _ _ cap(ArithmeticScopeCarrier.carrier_bound _ _ _ room)).
 pose(copy:=fun n x (h:derives G(row(e 1)(e 2)Scope[n;x]))=>
  ArithmeticScopeCarrier.lift_fact G (e 1)(Bank.source(e 1))(e 2)(v 0) Scope [n;x] room raw base h).
 pose(under_depth:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ depth).
 pose(outer:=fun x y=>Actions.recover G e v(a 2)k amount x y bank table limit depth).
 pose(inner:=fun x y=>Actions.recover G e v(Succ(a 2))(Succ k)amount x y bank table limit under_depth).
 pose(cut_scope:=fun body result sc arg_sc cut=>ArithmeticSubstitutionScope.scope_substitute G(e 1)(Bank.source(e 1))(e 2)(v 0)
  (a 2)Zero(a 7)body result room raw base(zero _ _)sc(copy _ _ arg_sc)cut).
 eapply(CutAppOffset.weak G beta a(e 1)(e 2)P k amount d D ds A B t u U r);
 [exact old|exact raw|exact bank|exact room|exact depth|exact limit| | | | | | |exact nat|exact ctx|exact sn].
 all:destruct beta;cbn [CutAppGuards.output] in *;open_rule old.
 all:first[exact contractum|eapply outer;[|first[exact domain|exact subject|exact arg|exact classifier|exact contractum]]
  |eapply inner;[|first[exact family|exact subject]]].
 all:first[solve[apply copy;pull old]|solve[eapply(cut_scope (a 5));[pull old|pull old|pull old]]|solve[eapply(cut_scope (a 6));[pull old|pull old|pull old]]].
Qed.
Print Assumptions weak.
