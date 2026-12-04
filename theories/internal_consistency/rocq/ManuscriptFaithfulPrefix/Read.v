(** Direct interface for the successor branch.  Each callback gets the old
    selected tree and its inference height at the actual preceding digit. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step.
From ManuscriptLookupPrice Require Schedule.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptShiftFunding Require Price.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptFaithfulPrefix Require Stage Fixed Select Offer Funds Endpoint.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation old e op xs:=(fact(e 21)(Succ(e 20))op xs).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation U:=(unary TSort).
Definition consumer G t tags a c X Z:=forall J f,mv G J f->forall q R H u p h x g,
 derives J(raw q R)->derives J(Depth.model(Schedule.depth q)H)->le J(rn f(t 20))q->
 le J(it Price.levels q)(rn f(t 0))->
 derives J(fact R(Succ q)Tree[p;tj(rn f(a 0))(rn f(a 1))(rn f X)(U u)])->
 derives J(Depth.tree(Schedule.depth q)H p h)->le J h(rn f c)->
 FormationChoice.selected J(act f t)(rn f tags)(rn f(a 0))(rn f(a 1))(rn f X)x g->
 derives J(rename_formula f Z).
Theorem from_offer G (t:env)tags (a:env)c X Z (cap:le G c(t 8))
 (offer:derives G(Offer.result t tags(a 0)(a 1)X c))(use:consumer G t tags a c X Z):derives G Z.
Proof.
 eapply(Offer.read _ _ _ _ _ _ _ _ offer);intros J f mf w data.
 pose(stage:=and_left _ _ _ data);pose(rest:=and_right _ _ _ data);pose(md:=and_left _ _ _ rest).
 eapply(Fixed.read _ _ _ (and_right _ _ _ rest));intros I g mg v rows.
 set(j:=fun i=>g(f i));rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mg _ md)as model1;rewrite Select.moved in model1.
 pose proof(mg _ (and_left _ _ _(and_right _ _ _ stage)))as inc;cbn [rename_formula]in inc.
 pose proof(mg _ (and_right _ _ _(and_right _ _ _ stage)))as fee;cbn [rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 pose(local:=and_left _ _ _ rows);pose(original:=and_left _ _ _ local);pose(rest0:=and_right _ _ _ original).
 pose(pay:=and_right _ _ _ rest0).
 pose(choice0:=and_left _ _ _(and_right _ _ _ rows));pose(meas:=and_right _ _ _(and_right _ _ _ rows)).
 clearbody choice0 meas pay.
 assert(choice:FormationChoice.selected I(act j t)(rn j tags)(rn j(a 0))(rn j(a 1))(rn j X)(v 2)(v 4)).
 { apply(FormationChoice.Select _ _ _ _ _ _ _ _ (v 1)(v 0)(v 3)(v 5)).
   - change(derives I(Faithful.formed(rn g(rn f(t 0)))(rn g(rn f(t 1)))(rn g(rn f tags))
      (rn g(rn f(a 0)))(rn g(rn f(a 1)))(rn g(rn f X))(v 0)(v 1)(v 2)(v 3)(v 4)))in choice0.
     repeat rewrite ArithmeticEquality.rename_term_comp in choice0;exact choice0.
   - change(derives I(Depth.tree(rn g(rn f(t 18)))(rn g(rn f(t 19)))(v 1)(v 5)))in meas.
     rewrite !ArithmeticEquality.rename_term_comp in meas;exact meas.
   - pose proof(mg _ (mf _ cap))as cc;cbn[rename_formula]in cc;rewrite !ArithmeticEquality.rename_term_comp in cc.
     change(le I(v 5)(rn g(rn f c)))in pay;rewrite ArithmeticEquality.rename_term_comp in pay;exact(transitive _ _ _ _ pay cc). }
 assert(move:mv G I j)by(intros A z;unfold j;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact(mg _ (mf _ z))).
 apply(use I j move(rn g(w 1))(rn g(w 2))(rn g(w 3))(v 0)(v 1)(v 5)(v 2)(v 4)).
 - exact(and_left _ _ _ model1).
 - exact(and_left _ _ _(and_right _ _ _ model1)).
 - change(le I(rn g(rn f(t 20)))(rn g(w 1)))in inc;rewrite ArithmeticEquality.rename_term_comp in inc;exact inc.
 - eapply transitive;[exact(ArithmeticTermTowerBounds.height_monotone _ _ Funds.shift_fee I(rn g(w 1)))|].
   change(le I(it ManuscriptWeakPrice.Price.scope_levels(rn g(w 1)))(rn g(rn f(t 0))))in fee;rewrite ArithmeticEquality.rename_term_comp in fee;exact fee.
 - pose proof(and_left _ _ _ original)as tr.
   change(derives I(fact(rn g(w 2))(Succ(rn g(w 1)))Tree[v 1;tj(rn g(rn f(a 0)))(rn g(rn f(a 1)))(rn g(rn f X))(U(v 0))]))in tr.
   repeat rewrite ArithmeticEquality.rename_term_comp in tr;exact tr.
 - exact(and_left _ _ _ rest0).
 - change(le I(v 5)(rn g(rn f c)))in pay;rewrite ArithmeticEquality.rename_term_comp in pay;exact pay.
 - exact choice.
Qed.
Theorem from_extension G t tags a c i X Z (world:Agreement.trace G t tags)
 (parent:derives G(old t Tree[Step.parent a c;RuleGraph.label RuleGraph.extend a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(Step.parent a c)))
 (decl:derives G(old t Tree[c;Physical.declaration a]))(tail:derives G(old t Lookup[a 1;i;X]))
 (cap:le G c(t 8))(use:consumer G t tags a c X Z):derives G Z.
Proof. exact(from_offer _ _ _ _ _ _ _ cap(Endpoint.from_extension _ _ _ _ _ _ _ world parent occ decl tail)use). Qed.
Print Assumptions from_extension.
