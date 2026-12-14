From Stdlib Require Import List Lia Arith.Compare_dec.
From SourceInduction Require Assembler PacketSchedule.
From ManuscriptMeasuredRules Require Ports Physical.
From ManuscriptMeasuredBinder Require Bank Node Select Projection Graft Endpoint.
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
Local Abbreviation node:=RuleGraph.product.
Local Abbreviation old:=RuleGraph.product_eq.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition regs right (a:env) i:=match i with 4=>a 4|_=>Projection.product right a i end.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h)in pull h'].
Lemma guards G W R right a (gd:derives G(RuleGraph.guard W R old a)):
 derives G(RuleGraph.guard W R node(regs right a)).
Proof.
 unfold RuleGraph.guard in gd;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_product make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in gd.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in gd.
 unfold RuleGraph.guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product_equality ArithmeticCheckerRules.rule_product make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 destruct right;repeat first[solve[pull gd]|apply eq_reflexivity|apply and_intro].
Qed.
Theorem side G W R lo out right a p q
 (v:=regs right a)(ps:=[p;q])(c:=RuleGraph.digit old a ps)
 (M:derives G(model W R(Succ W)))(tree:derives G(row W R Tree[c;RuleGraph.label old a]))
 (guard:derives G(RuleGraph.guard W R old a))(ticket:derives G(Ports.ticket W R lo out old a ps)):
 derives G(Side.saved out(RuleGraph.label node v)c).
Proof.
 pose(dom:=Ports.sides G W R lo out old a ps 0(a 0)(a 1)(a 4)(a 5)(U(a 8))eq_refl ltac:(cbn;lia)eq_refl ticket).
 pose(body:=Ports.sides G W R lo out old a ps 1(a 3)(ext(a 1)(a 4))(a 6)(a 7)(U(a 9))eq_refl ltac:(cbn;lia)eq_refl ticket).
 pose(wlo:=and_left _ _ _ ticket);pose(gd:=guards _ _ _ right _ guard).
 assert(fit:Workspace.small G v W).
 { intro i;destruct(lt_dec i 12)as [yes|no];[exact(Projection.small _ _ _ _ gd i yes)|].
   
   destruct i as [|[|[|[|[|i]]]]];try lia;unfold v,regs,Projection.product;rewrite nth_overflow;[apply zero|cbn;lia]. }
 pose(lift:=fun j cap (proof:derives G(Side.saved lo j cap))(paid:le G cap(codes ps))=>
  Side.grow G lo lo j cap(codes ps)(reflexive _ _)paid proof).
 apply(Graft.save _ W R lo out node v(codes ps)c M wlo(and_left _ _ _(and_right _ _ _ ticket))
  (fun i=>transitive _ _ _ _ (fit i)wlo)gd(eq_reflexivity _ _)).
 - split;[left;exact(lift _ p(and_left _ _ _ dom)(RuleStorage.component ps 0 G))|].
   split;[left;destruct right;[exact(lift _ q(and_right _ _ _ body)(RuleStorage.component ps 1 G))|
    exact(lift _ q(and_left _ _ _ body)(RuleStorage.component ps 1 G))]|exact tt].
 - apply Projection.last.
 - exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 tree)wlo).
Qed.

Theorem right_sort G W R lo out a ps j
 (size:length ps=length(RuleGraph.kids old a))(M:derives G(model W R(Succ W)))
 (tree:derives G(row W R Tree[RuleGraph.digit old a ps;RuleGraph.label old a]))
 (guard:derives G(RuleGraph.guard W R old a))(ticket:derives G(Ports.ticket W R lo out old a ps))
 (shape:derives G(Eq(U j)(a 7)))(grade:derives G(Eq(nc 0)(a 9))):
 derives G(PacketSchedule.packet Joint.joint out(RuleGraph.digit old a ps)(RuleGraph.label old a)).
Proof.
 destruct ps as [|p [|q [|s ps]]];try discriminate.
 exact(Joint.equality _ _ _ _ _ _ _ _ (side _ _ _ _ _ false _ _ _ M tree guard ticket)
  (Endpoint.side _ _ _ _ _ true _ _ _ _ M tree guard ticket shape grade)).
Qed.
Theorem matched G W R lo out a ps
 (size:length ps=length(RuleGraph.kids old a))(M:derives G(model W R(Succ W)))
 (tree:derives G(row W R Tree[RuleGraph.digit old a ps;RuleGraph.label old a]))
 (guard:derives G(RuleGraph.guard W R old a))(ticket:derives G(Ports.ticket W R lo out old a ps))
 (same:derives G(Eq(a 4)(a 5))):
 derives G(PacketSchedule.packet Joint.joint out(RuleGraph.digit old a ps)(RuleGraph.label old a)).
Proof.
 destruct ps as [|p [|q [|x ps]]];try discriminate.
 apply Joint.equality.
 - exact(side G W R lo out false a p q M tree guard ticket).
 - eapply Joint.wire;[|exact(side G W R lo out true a p q M tree guard ticket)].
   apply ArithmeticTypedSourceApplicationRules.tj_equal;try apply eq_reflexivity.
   unfold pi,binary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
   apply ArithmeticCallCongruence.pair_equal;[exact same|apply eq_reflexivity].
Qed.
Print Assumptions right_sort.
Print Assumptions matched.
