(** Regularity of an original lambda. The original domain and family proofs
    type the product at the maximum of its decoded domain and codomain ranks. *)
From Stdlib Require Import List Lia.
From ManuscriptSourceTypingCases Require OriginalNode Grade.
From ManuscriptSourceTypingCases Require Import Universes.
From ManuscriptMeasuredRules Require Generic Propagation Ports Stronger Classifier.
From ManuscriptMeasuredBinder Require Bank Projection Node.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptShiftInduction Require Emit.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rich:=Classifier.joint.
Local Abbreviation lam:=RuleGraph.abstraction.
Local Abbreviation pi:=RuleGraph.product.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition regs (a:env) v g:=fun i=>nth i[a 0;a 1;a 2;a 3;a 4;a 5;a 7;a 8;a 9;a 10;v;g]Zero.

Lemma make_guard G Q R a v g (base:derives G(RuleGraph.guard Q R lam a))
 (rank:derives G(row Q R Natural[g;v]))(max:derives G(row Q R Maximum[Succ(a 9);a 10;v])):
 derives G(RuleGraph.guard Q R pi(regs a v g)).
Proof.
 open_guard ArithmeticCheckerRules.rule_lambda base.
 unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_product
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 repeat first[assumption|solve[pull base]|apply eq_reflexivity|apply and_intro].
Qed.
Theorem save G W R lo out a p q b S v g
 (ps:=[p;q;b])(c:=RuleGraph.digit lam a ps)(z:=it 512 lo)
 (src:derives G(model W R(Succ W)))(mid:derives G(model z S(Succ z)))
 (max:derives G(row z S Maximum[Succ(a 9);a 10;v]))(rank:derives G(row z S Natural[g;v]))
 (guard:derives G(RuleGraph.guard W R lam a))(node:derives G(row W R Tree[c;RuleGraph.label lam a]))
 (bill:derives G(Ports.ticket W R lo out lam a ps)):
 derives G(Side.saved out(RuleGraph.label pi(regs a v g))c).
Proof.
 pose(inc:=and_left _ _ _ bill).
 pose(raised:=transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 512 G lo)).
 pose(old:=Carriers.guards _ _ _ _ _ _ _ src mid raised guard).
 pose(gd:=make_guard G z S a v g old rank max).
 pose(dom:=and_left _ _ _(Ports.child G W R lo out lam a ps 0 eq_refl ltac:(cbn;lia)bill)).
 pose(fam:=and_left _ _ _(Ports.child G W R lo out lam a ps 1 eq_refl ltac:(cbn;lia)bill)).
 apply(OriginalNode.save G W R lo out pi(regs a v g)[p;q](codes ps)c src inc(and_left _ _ _(and_right _ _ _ bill))
   eq_refl (dom,(fam,tt))).
 - intros [|[|i]] x mem;try(destruct i;discriminate);injection mem as <-;[exact(RuleStorage.component ps 0 G)|exact(RuleStorage.component ps 1 G)].
 - apply Projection.last.
 - exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 node)inc).
 - intros i;destruct(Compare_dec.lt_dec i 12)as [inside|outside].
   + exact(Projection.small G z S _ gd i inside).
   + unfold regs;rewrite nth_overflow;[apply zero|cbn;lia].
 - intros J f mv T dst. pose proof(mv _ mid)as bank;rewrite model_rename in bank.
   pose proof(mv _ gd)as g0;rewrite Generic.guards in g0.
   eapply Carriers.guards;[exact bank|exact dst| |exact g0].
   unfold z;rewrite ArithmeticTermTowerBounds.iterate_rename;apply ArithmeticTermTowerBounds.height_monotone;lia.
 - apply eq_reflexivity.
Qed.
Theorem abstraction:Generic.at_rule rich lam.
Proof.
 intros G W R lo out a [|p [|q [|b [|extra tail]]]] len src node guard credit;try discriminate.
 pose(t:=Stronger.forget _ _ _ _ _ _ _ _ len node credit).
 pose(inc:=and_left _ _ _ t).
 assert(grades:derives G(And(row W R Natural[a 7;a 9])(row W R Natural[a 8;a 10]))).
 { open_guard ArithmeticCheckerRules.rule_lambda guard;apply and_intro;pull guard. }
 eapply(Grade.choose G lo(a 9)(a 10)_
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1(and_left _ _ _ grades))inc)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 1(and_right _ _ _ grades))inc)).
 intros J f mv S v g mid max rank;rewrite PacketSchedule.packet_ren,Emit.digit_ren,CutClause.label_ren.
 pose proof(mv _ src)as M;rewrite model_rename in M.
 pose proof(mv _ node)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite Emit.digit_ren,CutClause.label_ren in tr.
 pose proof(mv _ guard)as gd;rewrite Generic.guards in gd.
 pose proof(mv _ t)as tk;unfold Ports.ticket in tk;rewrite Assembler.ticket_ren,CutClause.kids_ren,ArithmeticTypedSourceApplicationRules.codes_rename in tk.
 apply Propagation.at_typing;apply(Joint.typing _ _ _ _ _ _ _ g).
 exact(save J (rn f W)(rn f R)(rn f lo)(rn f out)(act f a)(rn f p)(rn f q)(rn f b)S v g M mid max rank gd tr tk).
Qed.
Print Assumptions abstraction.
