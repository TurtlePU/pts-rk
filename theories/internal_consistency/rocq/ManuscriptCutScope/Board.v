(** Compact original tables for a lifted operand and for the hidden product
    of original typing rule 6 or signed rule 11. All sizes use the root width. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptCutTip Require Scoped Step.
From ManuscriptFormationGraph Require CutAppHidden CutAppGuards RuleGraph CutSpine.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticRawSubstitutionModelSyntax ArithmeticShiftEnvelopes ArithmeticCallBounds
 ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticNaturalFunctionality ArithmeticModelCarrier ArithmeticCheckerRules
 ArithmeticHornInstanceSyntax ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation subtarget:=ArithmeticRawSubstitutionModelSyntax.target.
Definition head W:=invoke Scope[W;pi W W].
Definition width W:=Add(Scoped.width W)(head W).
Definition output W:=subtarget(width W).
Definition stages:=Nat.max (ArithmeticTermTowerBounds.height(output(Var 0)))
 (ArithmeticTermTowerBounds.height(ArithmeticShiftEnvelopes.limit(Scoped.width(Var 0)))).
Definition price W:=it stages W.
Lemma width_sub W f:subst_term f(width W)=width(subst_term f W).
Proof. unfold width,head;cbn [subst_term];rewrite Scoped.width_sub,ArithmeticCallSyntax.invoke_subst;
 cbn [map];rewrite ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma width_ren W f:rename_term f(width W)=width(rename_term f W).
Proof. unfold width,head;cbn [rename_term];rewrite Scoped.width_ren,ArithmeticCallSyntax.invoke_rename;
 cbn [map];rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma output_ren W f:rename_term f(output W)=output(rename_term f W).
Proof. unfold output;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,width_ren;reflexivity. Qed.
Lemma prices G W:
 (derives G(Le(output W)(price W))*derives G(Le(ArithmeticShiftEnvelopes.limit(Scoped.width W))(price W)))%type.
Proof.
 split.
 - pose proof(ArithmeticTermTowerBounds.expression_bound (output(Var 0)) G(fun _=>W) W (fun _=>reflexive _ _)) as h.
   unfold output at 1 in h;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,width_sub in h.
   eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone,Nat.le_max_l].
 - pose proof(ArithmeticTermTowerBounds.expression_bound (ArithmeticShiftEnvelopes.limit(Scoped.width(Var 0))) G(fun _=>W) W (fun _=>reflexive _ _)) as h.
   rewrite ArithmeticShiftEnvelopes.limit_subst,Scoped.width_sub in h.
   eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone,Nat.le_max_r].
Qed.
Definition old_room G W:derives G(Le W(width W)).
Proof. eapply transitive;[exact(ArithmeticCallBounds.call_field G Scope[W;pi W W]0)|apply ArithmeticDigitBounds.extend_left]. Qed.
Lemma query G W n A B (depth:derives G(Le n W))(dom:derives G(Le A W))(fam:derives G(Le B W)):
 derives G(Le(invoke Scope[n;pi A B])(width W)).
Proof. eapply transitive with (t:=head W);[|apply ArithmeticDigitBounds.extend_left].
 unfold head,invoke,binary,unary;repeat first[exact dom|exact fam|exact depth|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. Qed.
Local Ltac guards h:=unfold RuleGraph.guard in h;
 cbn[CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Lemma original_number G beta (a:env) W R (g:derives G(RuleGraph.guard W R(CutAppGuards.tag beta)a)):
 derives G(fact R(Succ W)Natural[a 0;a 2]).
Proof. destruct beta;guards g;exact(and_left _ _ _ g). Qed.
Lemma guards_copy G beta (a:env) W R C S (old:derives G(model W R(Succ W)))
 (dst:derives G(model C S(Succ C)))(space:derives G(Le W C))
 (g:derives G(RuleGraph.guard W R(CutAppGuards.tag beta)a)):derives G(RuleGraph.guard C S(CutAppGuards.tag beta)a).
Proof. pose(copy:=fun op xs=>ArithmeticModelCarrier.original_fact G W C R S op xs space old dst).
 destruct beta;guards g;unfold RuleGraph.guard;
 cbn[CutAppGuards.tag RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_application
  ArithmeticCheckerRules.rule_beta make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas];
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 all: repeat (apply and_intro;[apply copy;exact(and_left _ _ _ g)|let r:=fresh "tail" in pose proof(and_right _ _ _ g)as r;clear g;rename r into g]);exact g.
Qed.
Print Assumptions prices.
Print Assumptions guards_copy.
Eval vm_compute in stages.
