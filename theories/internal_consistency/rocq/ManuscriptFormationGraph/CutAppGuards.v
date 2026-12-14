(** The two original dependency squares. The second beta square uses the
    body and contractum; the first uses the hidden family and classifier. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptPassOutputs Require DeletedApplication.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCheckerRules ArithmeticShiftEnvelopes ArithmeticHornInstanceSyntax ArithmeticModelCarrier ArithmeticScopeCarrier
 ArithmeticShiftOutputScope ArithmeticSubstitutionScope ArithmeticSuccessorDeductions ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sc W R n x:=(row W R Scope[n;x]).
Local Abbreviation sub W R k z x y:=(row W R Substitute[k;z;x;y]).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition tag (beta:bool):=if beta then RuleGraph.beta else RuleGraph.application.
Definition output (beta:bool)(a:env):=if beta then a 12 else a 8.
Definition fresh (beta:bool)(a:env)d D n ds A B t u U r:env:=
 fun i=>nth i[d;D;n;ds;A;B;t;u;if beta then a 8 else U;a 9;a 10;a 11;U;r]Zero.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in pull r].
Local Ltac open_guards h:=unfold RuleGraph.guard in h;
 cbn[tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h;cbn [map subst_term] in h.
Theorem cut G (beta:bool)(a:env) C S Q R n k z l d D ds A B t u U r b
 (old:derives G(RuleGraph.guard C S(tag beta)a))
 (raw:derives G(model C S(Succ C)))(dst:derives G(model Q R(Succ Q)))
 (narrow:derives G(Le(ArithmeticScopeCarrier.scope_limit C)Q))
 (shift_room:derives G(Le(ArithmeticShiftEnvelopes.limit C)Q))
 (wide:derives G(Le(it 153 b)Q))
 (depth:derives G(Eq(a 2)(Succ n)))(cutoff:derives G(Le k n))
 (zscope:derives G(sc C S n z))(raise:derives G(row C S Shift[Zero;z;l]))
 (domain:derives G(sub C S k z(a 4)A))(family:derives G(sub C S (Succ k)l(a 5)B))
 (term_image:derives G(if beta then sub C S (Succ k)l(a 6)t else sub C S k z(a 6)t))
 (arg:derives G(sub C S k z(a 7)u))(classifier:derives G(sub C S k z(output beta a)U))
 (contractum:derives G(if beta then sub C S k z(a 13)r else Eq Zero Zero))
 (nat:derives G(row Q R Natural[d;n]))(ctx:derives G(row Q R Context[n;D]))
 (succ_depth:derives G(if beta then row Q R Natural[ds;Succ n] else Eq Zero Zero))
 (nb:derives G(Le n b))(ub:derives G(Le u b))(bb:derives G(Le B b))
 (tb:derives G(if beta then Le t b else Eq Zero Zero)):
 derives G(RuleGraph.guard Q R(tag beta)(fresh beta a d D n ds A B t u U r)).
Proof.
 pose(copy:=fun op xs (v:derives G(row C S op xs))=>ArithmeticScopeCarrier.lift_fact _ _ _ _ _ _ _ narrow raw dst v).
 pose(operand:=copy _ _ zscope).
 pose(lifted:=ArithmeticShiftOutputScope.output_scope _ _ _ _ _ n Zero z l raw dst shift_room(zero _ _)zscope(copy _ _ raise)).
 pose(under_cut:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ cutoff).
 assert(old_sc:forall x,derives G(sc C S(a 2)x)->derives G(sc C S(Succ n)x))
  by (intros;eapply two_equal;[exact depth|apply eq_reflexivity|eassumption]).
 assert(old_body:forall x,derives G(sc C S(Succ(a 2))x)->derives G(sc C S(Succ(Succ n))x))
  by (intros;eapply two_equal;[apply ArithmeticEquality.successor,depth|apply eq_reflexivity|eassumption]).
 pose(outer:=fun x y s g=>ArithmeticSubstitutionScope.scope_substitute G C Q S R n k z x y narrow raw dst cutoff (old_sc x s) operand g).
 pose(inner:=fun x y s g=>ArithmeticSubstitutionScope.scope_substitute G C Q S R(Succ n)(Succ k)l x y narrow raw dst under_cut (old_body x s) lifted g).
 destruct beta;cbn [output] in *;open_guards old.
 all: assert(su:derives G(sc C S(Succ n)(a 7)))by(apply old_sc;pull old).
 all: assert(square:forall x y X Y,derives G(sc C S(Succ(a 2))x)->derives G(sub C S Zero(a 7)x y)->
    derives G(sub C S k z y Y)->derives G(sub C S(Succ k)l x X)->derives G(Le X b)->derives G(sub Q R Zero u X Y)).
 all: try (intros x y X Y scope original image bound_image fits;
   eapply (DeletedApplication.square G C S Q R n k z(a 7)x y u X l Y b);
   [unfold DeletedApplication.diagram;repeat first[assumption|exact(old_body _ scope)|apply and_intro]|exact dst|exact nb|exact ub|exact fits|exact wide]).
 all:unfold RuleGraph.guard;cbn[tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst;cbn[map subst_term fresh nth].
 all:repeat first[exact nat|exact ctx|exact succ_depth|apply eq_reflexivity|
   solve[eapply outer;[|first[exact domain|exact arg|exact term_image]];pull old]|solve[eapply inner;[|first[exact family|exact term_image]];pull old]|
   solve[apply copy;pull old]|solve[eapply square;[| |first[exact classifier|exact contractum]|first[exact family|exact term_image]|first[exact bb|exact tb]];pull old]|apply and_intro].
Qed.
Print Assumptions cut.
