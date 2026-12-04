(** A retained root can have positive total count.  Its physical link
    fixes the two result wires; its children supply the forward paths. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptPositiveRouting Require HitTyping RoundBudget Settings.
From ManuscriptPricedSubjectSite Require Fees Subject.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptHitCommon Require Edge.
From ManuscriptPricedReturn Require Heights Payment.
From ManuscriptPassCertificateCost Require Double Composition.
From ManuscriptPricedErasure Require Erasure.
From ManuscriptPricedSubject Require Result Prefix.
From ManuscriptPricedLift Require Endpoint.
From ManuscriptCompactPassInput Require TypedWire.
From ManuscriptOuterRetained Require Site.
From ManuscriptOuterSubject Require Geometry Join.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation ap:=TypingProgram.ap.
Local Abbreviation rn:=rename_term.
Local Abbreviation height:=ManuscriptHitPricedStart.Endpoint.height.

Section Site.
Context G (e a t:RoundLogic.env)(l g ef:term)(s:Site.input G e a t)
 (left:derives G(Edge.rows(e 6)(e 7)(a 0)(a 7)(t 2)l g ef))
 (paid:derives G(Composition.ticket(e 20)(a 9)ef)).
Let phys:=Site.physical_rows s.
Let models:=Site.models s.
Let fund:=Site.funding s.

Lemma operator_size:le G(t 2)(Q(e 12)).
Proof.
 pose(p:=fun j=>nth j[e 12;e 13;e 10;e 11;e 6;e 7;e 2;e 3;e 16;e 17;e 18;e 19;Succ(e 4);a 7;t 0;Zero;
 t 2;t 3;t 8;a 0;a 1;a 2;a 9;HitTyping.product a;a 13;a 1;a 2;t 11;HitTyping.product a;a 13]Zero).
 apply(TypedWire.priced G p).
 apply and_intro;[apply and_intro;[exact(Settings.old_raw _ _ models)|exact(Settings.old_typing _ _ models)]|].
 apply and_intro;[apply and_intro;[exact(Settings.raw _ _ models)|exact(Settings.dest_typing _ _ models)]|].
 apply and_intro;[exact(Settings.phy_raw _ _ models)|].
 apply and_intro;[exact(Settings.phy_pass _ _ models)|].
 apply and_intro;[exact(Site.operator_pass phys)|].
 apply and_intro;exact(and_left _ _ _ (Site.old_operator phys)) || exact(and_left _ _ _ (Site.operator s)).
Qed.
Definition budget:=Fees.budget e a.
Definition left_wire:=ap l(t 13).
Definition right_wire:=ap g(t 14).
Definition result:=Join.written(e 6)(e 7)(a 0)(ap(a 7)(a 8))(t 6)left_wire right_wire budget.

Theorem from_site:derives G result.
Proof.
 pose(whole:=and_left _ _ _(Site.whole phys));pose(operand:=and_left _ _ _(Site.old_operand phys)).
 pose(right:=Site.path s).
 pose(op:=and_left _ _ _ left);pose(fn:=and_left _ _ _(and_right _ _ _ left)).
 pose(arg:=and_left _ _ _ right);pose(val':=and_left _ _ _(and_right _ _ _ right)).
 pose(raw:=Settings.raw _ _ models);pose(six:=Settings.dest_typing _ _ models).
 pose(stay:=and_left _ _ _(Site.shape _ _ _ _ s)).
 pose(window:=Geometry.window e).
 pose(w0:=transitive _ _ _ _(Geometry.old_width G e fund)(ArithmeticTermTowerBounds.increasing 960 G(e 20))).
 assert(erase:forall x y,derives G(Edge.code(e 6)(e 7)(a 0)x y)->le G x(Q(e 12))->le G y(Q(Fees.side e a))).
 { intros x y row size;eapply transitive;[|apply Double.mono,Payment.code,Heights.unit].
   eapply Erasure.bound;[exact raw|exact six|exact row|].
   exact(transitive _ _ _ _ size(Double.mono _ _ _(Fees.input_height G e fund a))). }
 pose(h:=height e a);pose(d:=Fees.side e a).
 assert(cost:le G(Q(Prefix.height d h)) budget).
 { eapply transitive;[exact(Double.bump 15 G(Prefix.height d h))|exact(Fees.charge G e a)]. }
 assert(key_room:le G budget window).
 { eapply transitive;[exact(Geometry.ticket G e fund _ _ _ _ _ _ _ whole)|].
   apply ArithmeticTermTowerBounds.height_monotone;lia. }
 assert(dst:le G(ap(t 2)(t 4))window).
 { eapply left_equality;[exact(symmetry _ _ _ stay)|].
   exact(transitive _ _ _ _(Workspace.field _ _ _ _ _ 5(Site.kept phys))(Geometry.store G e fund)). }
 pose(proof:=Join.construct G(e 2)(e 3)(e 6)(e 7)(a 0)(a 7)(a 8)(t 2)(t 4)l(t 13)g(t 14)ef(t 15)d h window
   raw six op arg fn val' (and_right _ _ _(and_right _ _ _ left))(and_right _ _ _(and_right _ _ _ right))
   (erase _ _ arg(transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 operand)(ArithmeticTermTowerBounds.increasing 2 G(e 12))))
   (erase _ _ fn operator_size)
   (transitive _ _ _ _ paid(Double.mono _ _ _(Heights.operator _ _ _ _)))
   (transitive _ _ _ _(Site.edge_price s)(Double.mono _ _ _(Heights.operand _ _ _ _)))
   (Geometry.raw_room _ _ fund)(Geometry.six_room _ _ fund)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 whole)w0)
   (transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 whole)w0)dst(transitive _ _ _ _ cost key_room)).
 apply and_intro;[exact(and_left _ _ _ proof)|].
 apply and_intro;[eapply transport_input;[apply eq_reflexivity|exact stay|exact(and_left _ _ _(and_right _ _ _ proof))]|].
 eapply Endpoint.open_answer;[exact(and_right _ _ _(and_right _ _ _ proof))|];intros J f m key fee tree.
 rewrite Endpoint.answer_ren;apply(Endpoint.put _ _ _ _ _ _ _ key);[exact(transitive _ _ _ _ fee(m _ cost))|exact tree].
Qed.

Theorem read Z (use:forall J f,TypingViews.moves G J f->forall key,
 derives J(Edge.rows(rn f(e 6))(rn f(e 7))(rn f(a 0))(rn f(ap(a 7)(a 8)))(rn f(t 6))
   (rn f left_wire)(rn f right_wire)key)->
 derives J(Composition.ticket(rn f(e 20))(rn f(HitTyping.app_cert a))key)->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(proof:=from_site).
 eapply Endpoint.open_answer;[exact(and_right _ _ _(and_right _ _ _ proof))|];intros J f m key price tree.
 apply(use J f m key);[|exact price].
 pose proof(m _ (and_left _ _ _ proof))as lhs;pose proof(m _ (and_left _ _ _(and_right _ _ _ proof)))as rhs.
 rewrite erases_ren in lhs,rhs;exact(and_intro _ _ _ lhs(and_intro _ _ _ rhs tree)).
Qed.
Theorem subject:derives G(Subject.result e a l(t 13)(t 6)).
Proof.
 pose(proof:=from_site);exact(ManuscriptPricedSubject.Result.put _ _ _ _ _ _ _ _ right_wire(and_left _ _ _ proof)
 (and_left _ _ _(and_right _ _ _ proof))(and_right _ _ _(and_right _ _ _ proof))).
Qed.
End Site.
Print Assumptions read.
Print Assumptions subject.
