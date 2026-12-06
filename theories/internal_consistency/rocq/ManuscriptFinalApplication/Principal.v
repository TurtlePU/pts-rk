(** Rebuild the physical product at its own maximum grade, even when the
    offered formation ends in conversions. The two leaves retain their
    physical keys and their independently measured heights. *)
From Stdlib Require Import List Lia.
From ManuscriptFullCutOperator Require Witness Rows.
From ManuscriptMeasuredBinder Require Node Bank.
From ManuscriptFormationGraph Require MeasuredGraft GraftBudget RuleGraph ProductRows Children.
From ManuscriptFormationOperator Require Carriers.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require Resources.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticModelCarrier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation prod:=RuleGraph.product.
Local Abbreviation rr Q R op xs:=(fact R(Succ Q)op xs).

Lemma below G V H X K p h (src:derives G(Depth.model V H))(dst:derives G(Depth.model X K))(inc:le G V X)
 (has:derives G(DepthView.below V H p h)):derives G(DepthView.below X K p(Succ h)).
Proof.
 eapply(Children.open_below _ _ _ _ _ _ has);intros I f k m strict tree.
 rewrite DepthView.below_ren. pose proof(m _ src)as old;pose proof(m _ dst)as new;rewrite Depth.model_ren in old,new.
 exact(DepthView.put _ _ _ _ _ k (successor_right _ _ _ strict)(Carriers.height _ _ _ _ _ _ _ old new(m _ inc)tree)).
Qed.
Section Rebuild.
Context (G:list formula) (W R V H:term) (a b w:env) (Q O X K:term).
Let r:=Rows.registers a w.
Let ps:=[w 6;w 7].
Let p:=b 7.
Context (old:derives G(model W R(Succ W)))(depth:derives G(Depth.model V H))
 (raw:derives G(model Q O(Succ Q)))(dim:derives G(Depth.model X K))
 (room:le G(Bank.width W)Q)(vx:le G V X)(xfee:le G(Workspace.price Q)X)
 (clock:le G(Succ p)W)(data:derives G(Witness.data(Rows.frame W R V H a b)w)).
Let source:=and_left _ _ _ data.
Let guards:=and_right _ _ _ data.
Local Ltac extract h:=first[exact h|exact(and_left _ _ _ h)|let H':=constr:(and_right _ _ _ h)in extract H'].
Local Ltac select_row h:=unfold ProductRows.data,Witness.rest in h;cbn [ArithmeticClauseInvariant.formulas]in h;extract h.
Local Lemma fields:Workspace.small G r W.
Proof.
 pose(F:=source);unfold ProductRows.data in F;cbn [ArithmeticClauseInvariant.formulas]in F.
 pose(M:=guards);unfold Witness.rest in M;cbn [ArithmeticClauseInvariant.formulas]in M.
 let rec fields h:=first[
  exact(Payment.within _ _ _ _ _ 0(and_left _ _ _ h))|
  exact(Payment.within _ _ _ _ _ 1(and_left _ _ _ h))|
  exact(Payment.within _ _ _ _ _ 2(and_left _ _ _ h))|
  let r:=constr:(and_right _ _ _ h)in fields r]in
 intros i;do 12(destruct i;[first[fields F|fields M]|]);destruct i;apply zero.
Qed.
Theorem parent:derives G(And(rr Q O Tree[RuleGraph.digit prod r ps;RuleGraph.label prod r])
 (Depth.tree X K(RuleGraph.digit prod r ps)(Succ p))).
Proof.
 pose(inc:=transitive _ _ _ _(Node.low G W)room).
 pose(grow:=Carriers.guards _ _ _ _ _ prod r old raw inc (Rows.product_guard _ _ _ _ _ _ _ _ data)).
 pose(C:=source);unfold ProductRows.data in C;cbn[ArithmeticClauseInvariant.formulas]in C.
 pose(c1:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ C))))).
 pose(c2:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ C)))))).
 pose(copy:=fun k xs=>ArithmeticModelCarrier.original_fact G W Q R O k xs inc old raw).
 assert(s:Workspace.small G r(Node.field W)).
 { intro i;eapply transitive;[exact(fields i)|]. unfold Node.field,Workspace.price;rewrite <-ArithmeticTermTowerBounds.iterate_add;apply ArithmeticTermTowerBounds.increasing. }
 assert(g:derives G(GraftBudget.room(Workspace.price(Node.field W))Q p))by exact(transitive _ _ _ _ (Node.room G W p clock)room).
 pose(base:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G W)
  (ArithmeticTermTowerBounds.increasing 256 G(Workspace.price W))).
 pose(payload:=fun x (bound:le G x W)=>GraftBudget.raw G (Workspace.price(Node.field W))p x
   (transitive _ _ _ _ bound(transitive _ _ _ _ base(ArithmeticTermTowerBounds.increasing 256 G(Node.field W))))).
 eapply and_right.
 eapply(RuleGraph.construct G(Node.field W)Q O X K prod r p ps raw dim s(transitive _ _ _ _(Node.fee G W)room)
   g xfee(transitive _ _ _ _ clock inc)grow (eq_reflexivity _ _) eq_refl
   (payload _ (Payment.within _ _ _ _ _ 0 c1),(payload _ (Payment.within _ _ _ _ _ 0 c2),tt))
   (copy _ _ c1,(copy _ _ c2,tt))).
 intros [|[|i]] x member;try(destruct i;discriminate);inversion member;subst x.
 all:eapply below;[exact depth|exact dim|exact vx|extract C].
Qed.
End Rebuild.
Print Assumptions parent.
