(** Rank 12 at its source occurrence. Select both sides of the physical
    domain equality and the right family in the old context, change the
    declaration, and write the two original products at the parent key. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredProductRule Require Intake Scheduled.
From ManuscriptBinderSources Require Fields.
From ManuscriptChangedBinders Require Change Typed Window.
From ManuscriptChangedDomain Require Guards.
From ManuscriptBinderBudget Require Wide.
From ManuscriptFormationGraph Require RuleGraph CutClause.
From ManuscriptMeasuredRules Require Classifier Generic.
From ManuscriptEqualityFamily Require Walk.
From ManuscriptShiftInduction Require Emit.
From ManuscriptFormationOperator Require Side.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From SourceInduction Require PacketSchedule Assembler.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticScopeConstructors ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation op:=RuleGraph.product_eq.
Local Abbreviation U:=(unary TSort).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation rn:=rename_term.

Theorem at_bank G W R lo out a p q S
 (v:=Fields.regs true a(a 13)(a 12))(c:=Intake.parent a p q)(cap:=Scheduled.clock a p q)
 (raw:derives G(model W R(Succ W)))(mid:derives G(model(it 512 lo)S(Succ(it 512 lo))))
 (node:derives G(fact R(Succ W)Tree[c;RuleGraph.label op a]))
 (guard:derives G(RuleGraph.guard W R op a))(fund:derives G(Intake.bill W R lo out a p q)):
 derives G(PacketSchedule.packet Classifier.joint out c(RuleGraph.label op a)).
Proof.
 pose(inc:=and_left _ _ _ fund).
 pose(vis:=Fields.product_source G W R a guard).
 pose(small:=fun i=>transitive _ _ _ _ (Fields.bounded _ _ _ true a (a 13)(a 12)guard vis i)inc).
 pose(wb:=transitive _ _ _ _ inc(ArithmeticTermTowerBounds.increasing 512 G lo)).
 pose(data:=Intake.take _ _ _ _ _ _ _ _ node fund).
 pose(gd:=Typed.guards_copy _ _ _ _ _ v raw mid wb vis).
 pose(src:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wb raw mid(Intake.domain_tree _ _ _ _ _ _ _ _ data)).
 pose(floor:=ArithmeticTermTowerBounds.height_monotone 256 512 ltac:(lia) G lo).
 pose(sort_fit:=Workspace.pay G(U(Var 11))v lo ltac:(vm_compute;lia)small).
 pose(sort_scope:=ArithmeticScopeConstructors.leaf G false _ S(Succ(v 2))(v 11)(v 13)mid(Guards.beta _ _ _ _ gd)
  (eq_reflexivity _ _)(transitive _ _ _ _ (Workspace.pay G(invoke Scope[Succ(Var 2);U(Var 11)])v lo ltac:(vm_compute;lia)small)floor)).
 pose(clk:=transitive _ _ _ _ (Walk.levels G 0 4 cap ltac:(lia))(Window.wrap G(RuleGraph.label op a)(RuleGraph.key op a)[p;q])).
 pose(charge:=Change.slots G(RuleGraph.key op a)[p;q]0 1 p q eq_refl eq_refl).
 pose(req:=Change.Input G lo S v p q cap (v 7)(U(v 11))mid gd src charge
    (transitive _ _ _ _ clk(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 node)inc))
    (fun i _=>small i)(Guards.family' _ _ _ _ gd)sort_scope
    (transitive _ _ _ _ (small 7)(ArithmeticTermTowerBounds.increasing 256 G lo))sort_fit).
 pose(ds:=Intake.domains _ _ _ _ _ _ _ _ data);pose(bs:=Intake.families _ _ _ _ _ _ _ _ data).
 pose(rebased:=Change.from_saved _ _ _ _ _ _ _ _ _ req(and_left _ _ _ ds)(and_right _ _ _ ds)(and_right _ _ _ bs)).
 exact(Scheduled.write _ _ _ _ _ _ _ _ raw node guard fund rebased).
Qed.

Theorem at_rule:Wide.at_rule Classifier.joint RuleGraph.product_eq.
Proof.
 intros G W R lo out a [|p [|q [|s ps]]] len raw node guard bill;try discriminate.
 eapply(Supply.open_one Supply.raw G(it 512 lo)Zero Zero);intros J f mf S fee mid.
 rewrite ArithmeticTermTowerBounds.iterate_rename in mid.
 rewrite PacketSchedule.packet_ren,Emit.digit_ren,CutClause.label_ren.
 pose proof(mf _ raw)as src;rewrite model_rename in src.
 pose proof(mf _ node)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite Emit.digit_ren,CutClause.label_ren in tr.
 pose proof(mf _ guard)as gd;rewrite Generic.guards in gd.
 pose proof(mf _ bill)as tk;rewrite Assembler.ticket_ren,CutClause.kids_ren,ArithmeticTypedSourceApplicationRules.codes_rename in tk.
 exact(at_bank J(rn f W)(rn f R)(rn f lo)(rn f out)(act f a)(rn f p)(rn f q)S src mid tr gd tk).
Qed.
Definition builder:=Wide.builder Classifier.joint RuleGraph.product_eq at_rule.
Print Assumptions at_rule.
Print Assumptions builder.
