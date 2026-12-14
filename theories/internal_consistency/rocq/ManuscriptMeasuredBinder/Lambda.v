(** On the left of rule 13 the family and both endpoint typings use the
    original binder. The same construction handles either body when the
    two declaration codes agree. *)
From Stdlib Require Import List Lia Arith.Compare_dec.
From SourceInduction Require Assembler PacketSchedule.
From ManuscriptMeasuredRules Require Ports Physical.
From ManuscriptMeasuredBinder Require Bank Node Select Projection Graft.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationOperator Require Side.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptArithmeticDecoration Require RuleStorage.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticHornInstanceSyntax
 ArithmeticCallBounds ArithmeticTypedSourceApplicationRules ArithmeticCallCongruence.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation node:=RuleGraph.abstraction.
Local Abbreviation old:=RuleGraph.lambda_eq.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition regs right (a:env) i:=nth i[a 0;a 1;a 2;a 3;a 4;a 6;Projection.choose right(a 7)(a 8);a 9;a 10;a 11;a 12]Zero.
Local Ltac open_rule k rule h:=unfold RuleGraph.guard in h;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 rule make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in h;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h)in pull h'].
Lemma guards G W R right a (gd:derives G(RuleGraph.guard W R old a)):
 derives G(RuleGraph.guard W R node(regs right a)).
Proof.
 open_rule old ArithmeticCheckerRules.rule_lambda_equality gd.
 unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_lambda
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 destruct right;repeat first[solve[pull gd]|apply eq_reflexivity|apply and_intro].
Qed.
Lemma fit G W R right a (gd:derives G(RuleGraph.guard W R old a)):Workspace.small G(regs right a)W.
Proof.
 pose proof(guards _ _ _ right _ gd)as g;set(b:=regs right a)in g|-*.
 open_rule node ArithmeticCheckerRules.rule_lambda g.
 assert(d:derives G(row W R Natural[b 0;b 2]))by(pull g).
 assert(ctx:derives G(row W R Context[b 2;b 1]))by(pull g).
 assert(sc:derives G(row W R Scope[b 2;b 4]))by(pull g).
 assert(fam:derives G(row W R Scope[Succ(b 2);b 5]))by(pull g).
 assert(t:derives G(row W R Scope[Succ(b 2);b 6]))by(pull g).
 assert(l:derives G(row W R Natural[b 7;b 9]))by(pull g).
 assert(r:derives G(row W R Natural[b 8;b 10]))by(pull g).
 assert(next:derives G(row W R Natural[b 3;Succ(b 2)]))by(pull g).
 intros i;destruct(lt_dec i 11)as [bound|end0];[|unfold b,regs;rewrite nth_overflow;[apply zero|cbn;lia]].
 do 11(destruct i as [|i];[multimatch goal with H:derives _ (fact _ _ _ _) |- _ =>
 first[exact(Workspace.field _ _ _ _ _ 0 H)|exact(Workspace.field _ _ _ _ _ 1 H)]end|]);lia.
Qed.
Theorem side G W R lo out right a p b t
 (v:=regs right a)(ps:=[p;b;t])(c:=RuleGraph.digit old a ps)
 (M:derives G(model W R(Succ W)))(tree:derives G(row W R Tree[c;RuleGraph.label old a]))
 (guard:derives G(RuleGraph.guard W R old a))(ticket:derives G(Ports.ticket W R lo out old a ps)):
 derives G(Side.saved out(RuleGraph.label node v)c).
Proof.
 pose(dom:=Ports.sides G W R lo out old a ps 0(a 0)(a 1)(a 4)(a 5)(U(a 9))eq_refl ltac:(cbn;lia)eq_refl ticket).
 pose(body:=Ports.sides G W R lo out old a ps 1(a 3)(ext(a 1)(a 4))(a 7)(a 8)(a 6)eq_refl ltac:(cbn;lia)eq_refl ticket).
 pose(fam:=and_left _ _ _(Ports.child G W R lo out old a ps 2 eq_refl ltac:(cbn;lia)ticket)).
 pose(wlo:=and_left _ _ _ ticket).
 pose(lift:=fun j cap (proof:derives G(Side.saved lo j cap))(paid:le G cap(codes ps))=>
  Side.grow G lo lo j cap(codes ps)(reflexive _ _)paid proof).
 apply(Graft.save _ W R lo out node v(codes ps)c M wlo(and_left _ _ _(and_right _ _ _ ticket))
  (fun i=>transitive _ _ _ _ (fit _ _ _ right _ guard i)wlo)(guards _ _ _ right _ guard)(eq_reflexivity _ _)).
 - split;[left;exact(lift _ p(and_left _ _ _ dom)(RuleStorage.component ps 0 G))|].
   split;[right;exists t;exact(fam,RuleStorage.component ps 2 G)|].
   split;[left;destruct right;[exact(lift _ b(and_right _ _ _ body)(RuleStorage.component ps 1 G))|
    exact(lift _ b(and_left _ _ _ body)(RuleStorage.component ps 1 G))]|exact tt].
 - apply Projection.last.
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tree)wlo).
Qed.
Theorem matched G W R lo out a ps
 (size:length ps=length(RuleGraph.kids old a))(M:derives G(model W R(Succ W)))
 (tree:derives G(row W R Tree[RuleGraph.digit old a ps;RuleGraph.label old a]))
 (guard:derives G(RuleGraph.guard W R old a))(ticket:derives G(Ports.ticket W R lo out old a ps))
 (same:derives G(Eq(a 4)(a 5))):
 derives G(PacketSchedule.packet Joint.joint out(RuleGraph.digit old a ps)(RuleGraph.label old a)).
Proof.
 destruct ps as [|p [|b [|t [|x ps]]]];try discriminate.
 apply Joint.equality.
 - exact(side G W R lo out false a p b t M tree guard ticket).
 - eapply Joint.wire;[|exact(side G W R lo out true a p b t M tree guard ticket)].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;try apply eq_reflexivity.
   unfold lam,binary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[exact same|apply eq_reflexivity].
Qed.
Print Assumptions side.
Print Assumptions matched.
