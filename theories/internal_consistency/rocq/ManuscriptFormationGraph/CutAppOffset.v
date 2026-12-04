(** Offset replay uses one amount at every occurrence. The old rule supplies
    the otherwise hidden scopes of the two substitution results. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutAppGuards RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitution ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax
 ArithmeticOffsetSubstitutionCarrier ArithmeticModelCarrier ArithmeticScopeCarrier ArithmeticSubstitutionScope ArithmeticCheckerRules
 ArithmeticHornInstanceSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation SB:=ArithmeticOffsetSubstitutionSetup.source_bound. Local Abbreviation SR:=ArithmeticOffsetSubstitutionSetup.source_table.
Local Abbreviation Q:=ArithmeticOffsetSubstitutionSetup.target_bound. Local Abbreviation R:=ArithmeticOffsetSubstitutionSetup.target_table.
Local Abbreviation offset:=ArithmeticOffsetSubstitutionSyntax.offset.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Theorem weak G (beta:bool)(a:env) W O P k amount d D ds A B t u U r
 (old:derives G(RuleGraph.guard W O(CutAppGuards.tag beta)a))(raw:derives G(model W O(Succ W)))
 (models:derives G(ArithmeticOffsetSubstitutionSetup.conditions P))
 (space:derives G(Le(ArithmeticScopeCarrier.scope_limit W)(SB P)))
 (cutoff:derives G(Le k(a 2)))(limit:derives G(Le amount(SB P)))
 (domain:derives G(offset P k amount(a 4) A))(family:derives G(offset P(Succ k)amount(a 5) B))
 (subject:derives G(offset P(if beta then Succ k else k)amount(a 6) t))
 (arg:derives G(offset P k amount(a 7) u))(classifier:derives G(offset P k amount(CutAppGuards.output beta a) U))
 (contractum:derives G(if beta then offset P k amount(a 13)r else Eq Zero Zero))
 (nat:derives G(row(Q P)(R P)Natural[d;Add(a 2)amount]))(ctx:derives G(row(Q P)(R P)Context[Add(a 2)amount;D]))
 (sn:derives G(if beta then row(Q P)(R P)Natural[ds;Succ(Add(a 2)amount)] else Eq Zero Zero)):
 derives G(RuleGraph.guard(Q P)(R P)(CutAppGuards.tag beta)(CutAppGuards.fresh beta a d D (Add(a 2)amount)ds A B t u U r)).
Proof.
 pose(base:=ArithmeticOffsetSubstitutionSetup.source_model G P models).
 pose(copy:=fun op xs (h:derives G(row W O op xs))=>ArithmeticScopeCarrier.lift_fact _ _ _ _ _ _ _ space raw base h).
 pose(grade:=fun op xs (h:derives G(row W O op xs))=>ArithmeticOffsetSubstitutionCarrier.source_fact G P op xs models(copy _ _ h)).
 pose(move:=fun op xs (h:derives G(row(ArithmeticOffsetSubstitutionSetup.raw_source_bound P)(ArithmeticOffsetSubstitutionSetup.raw_source_table P)op xs))=>
 ArithmeticModelCarrier.original_fact G _ _ _ _ op xs(transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ models)
 (ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ models))(ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ models)
 (ArithmeticOffsetSubstitutionSetup.target_model _ _ models)h).
 pose(outer:=fun x y s g=>move _ _ (ArithmeticOffsetSubstitutionCarrier.offset_scope G P (a 2)k amount x y models limit cutoff(copy _ _ s)g)).
 pose(inner:=fun x y s g=>move _ _ (ArithmeticOffsetSubstitutionCarrier.body_scope G P (a 2)k amount x y models limit cutoff(copy _ _ s)g)).
 destruct beta;cbn [CutAppGuards.output] in *;unfold RuleGraph.guard in old;
 cbn[CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in old;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in old.
 all:assert(arg_scope:derives G(row W O Scope[a 2;a 7]))by(pull old).
 all:assert(square:forall x y X Y,derives G(row W O Scope[Succ(a 2);x])->derives G(row W O Substitute[Zero;a 7;x;y])->
    derives G(offset P k amount y Y)->derives G(offset P(Succ k)amount x X)->derives G(row(Q P)(R P)Substitute[Zero;u;X;Y])).
 all:try(intros x y X Y sc cut image under_binder;
    exact(ArithmeticOffsetSubstitution.substitute_transport G P (a 2)Zero k(a 7)x y amount u X Y
     models(zero _ _)cutoff(copy _ _ arg_scope)(copy _ _ sc)
     (ArithmeticSubstitutionScope.scope_substitute G W(SB P)O(SR P)(a 2)Zero(a 7)x y space raw base(zero _ _)sc(copy _ _ arg_scope)cut)
     (copy _ _ cut)limit arg under_binder image)).
 all:unfold RuleGraph.guard;cbn[CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn[map subst_term CutAppGuards.fresh nth].
 all:repeat first[exact nat|exact ctx|exact sn|apply eq_reflexivity|
   solve[eapply outer;[|first[exact domain|exact arg|exact subject]];pull old]|
   solve[eapply inner;[|first[exact family|exact subject]];pull old]|
   solve[eapply grade;pull old]|solve[eapply square;[| |first[exact classifier|exact contractum]|first[exact family|exact subject]];pull old]|apply and_intro].
Qed.
Print Assumptions weak.
