(** Write a product whose family is a literal universe. The context proof
    for the family is rebuilt from the selected formation of this domain. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBinder Require Bank Node Select.
From ManuscriptFormationDepth Require SymbolicRules.
From ManuscriptFormationGraph Require ChangedSort RuleGraph MeasuredRow CutClause.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormationOperator Require Side Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax ArithmeticCallSyntax
 ArithmeticCallBounds ArithmeticArgumentPruning ArithmeticTypedSourceTreeViews ArithmeticTermTowerBounds
 ArithmeticTypedSourceApplicationRules ArithmeticCallCongruence ArithmeticSuccessorDeductions ArithmeticFactTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation U:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation k:=RuleGraph.product.
Local Abbreviation px:=Workspace.price.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Definition dom (a:env):=tj(a 0)(a 1)(a 4)(U(a 6)).
Definition regs (a:env) p h i iv :=SymbolicRules.get[a 0;a 1;a 2;a 3;a 4;a 6;a 8;p;h;i;iv].
Lemma dom_ren a f:rn f(dom a)=dom(act f a).
Proof. unfold dom;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Local Ltac pull h:=first[exact h|exact(and_left _ _ _ h)|let h':=constr:(and_right _ _ _ h)in pull h'].
Lemma extend_guards G Q R a p h i iv (guard:derives G(RuleGraph.guard Q R k a)):
 facts G Q R(SymbolicRules.guards SymbolicRules.extend(regs a p h i iv)).
Proof.
 unfold RuleGraph.guard in guard;cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas]in guard.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in guard.
 repeat split;pull guard.
Qed.

Theorem from_domain G z R H a p h i iv m c
 (Q:=Bank.width z)(V:=px Q)(v:=regs a p h i iv)
 (raw:derives G(model Q R(Succ Q)))(dim:derives G(Depth.model V H))(fit:Workspace.small G a z)
 (guard:derives G(RuleGraph.guard Q R k a))(index:derives G(row Q R Natural[i;iv]))
 (family:derives G(Eq(U i)(a 5)))(grade:derives G(Eq(nc 0)(a 7)))
 (domain:derives G(row Q R Tree[p;dom a]))(height:derives G(Depth.tree V H p h))
 (cp:le G p z)(ci:le G i z)(cv:le G iv z)
 (reserve:le G(Succ(Succ h))m)(within:le G(Succ m)c)(bound:le G c z):
 derives G(MeasuredRow.pack Q R V H(RuleGraph.label k a)c).
Proof.
 pose(hm:=transitive _ _ _ _(ArithmeticCallBounds.forget_successor _ _ _
   (ArithmeticCallBounds.forget_successor _ _ _ reserve))(ArithmeticCallBounds.forget_successor _ _ _ within)).
 pose(hz:=transitive _ _ _ _ hm bound).
 assert(small:Workspace.small G v z).
 { intros [|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]];first[apply fit|exact cp|exact hz|exact ci|exact cv|destruct j;apply zero]. }
 assert(rw:le G(px(px z))Q).
 { change (le G(Node.field z)Q);eapply transitive;[apply ArithmeticTermTowerBounds.increasing|apply Node.fee]. }
 assert(dw:le G(px(px(px z)))V).
 { exact(transitive _ _ _ _ (Node.fee G z)(ArithmeticTermTowerBounds.increasing 256 G Q)). }
 pose(out:=ChangedSort.from_domain G z Q R V H v raw dim small rw dw(extend_guards _ _ _ _ _ _ _ _ guard)index domain height).
 set(b:=ChangedSort.written v).
 assert(bfit:le G b(Node.field z)).
 { change b with(subst_term v(ChangedSort.written Var)).
   eapply transitive;[apply ArithmeticTermTowerBounds.expression_bound;exact small|].
   unfold Node.field,Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add.
   apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia. }
 assert(lab:derives G(Eq(tj(a 3)(ext(a 1)(a 4))(U i)(U(nc 0)))
  (tj(a 3)(ext(a 1)(a 4))(a 5)(U(a 7))))).
 { apply ArithmeticTypedSourceApplicationRules.tj_equal;[apply eq_reflexivity|apply eq_reflexivity|exact family|].
   apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact grade]. }
 pose(body:=two_equal _ _ _ _ _ _ _ _ (eq_reflexivity G b)lab(and_left _ _ _ out)).
 pose(inc:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G z)(ArithmeticTermTowerBounds.increasing 256 G(px z))).
 apply(Node.write G z R H k a[p;b]m c raw dim(fun j=>transitive _ _ _ _ (fit j)inc)guard(eq_reflexivity _ _)eq_refl).
 - intros [|[|j]] x at0;try(destruct j;discriminate);injection at0 as <-;[exact(transitive _ _ _ _ cp inc)|exact bfit].
 - exact(domain,(body,tt)).
 - intros [|[|j]] x at0;try(destruct j;discriminate);injection at0 as <-.
   + refine(DepthView.put _ _ _ _ _ _ _ height).
     apply ArithmeticSuccessorDeductions.successor_monotone;do 2 apply ArithmeticCallBounds.forget_successor;exact reserve.
   + exact(DepthView.put _ _ _ _ _ _ (ArithmeticSuccessorDeductions.successor_monotone _ _ _ reserve)(and_right _ _ _ out)).
 - exact within.
 - exact bound.
Qed.
Print Assumptions from_domain.
