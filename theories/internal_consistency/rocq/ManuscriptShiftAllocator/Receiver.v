From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticAdditionCancellation ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptShiftNodes Require Space Graph Edges.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationOperator Require Tiles.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Bank Actions Allocate.
From ManuscriptStandaloneWeak Require Site Fixed Operations.
From ManuscriptShiftInduction Require Walk Selected Formation Banks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tagger W H:=(SubjectTags.model(Storage.ceiling W)H).
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).

Definition extra W Q T U N (i:nat):=nth (i-21)[T;U;Space.width W Q;N]Zero.
Definition installed W R a S H O T U N:=Formation.extended W R a S H O(extra W(Board.Q W(Site.height a))T U N).

Lemma width_ren W Q f:rn f(Space.width W Q)=Space.width(rn f W)(rn f Q).
Proof. unfold Space.width,Workspace.price,Space.fields;rewrite ArithmeticTermTowerBounds.iterate_rename;cbn[rename_term];rewrite !TagPackets.ceiling_ren;reflexivity. Qed.
Definition bundle W Q S T U N:=And(tagger W T)(And(tagger Q U)(Edges.graph Q S(Space.width W Q)N)).
Definition bill W Q T U N:=And(Le T(cap(Storage.ceiling W)))(And(Le U(cap(Storage.ceiling Q)))(Le N(Graph.bill W Q))).
Lemma bill_ren W Q T U N f:rename_formula f(bill W Q T U N)=bill(rn f W)(rn f Q)(rn f T)(rn f U)(rn f N).
Proof. unfold bill,Graph.bill,ArithmeticFiniteSetActions.capacity;cbn [rename_formula rename_term];rewrite !TagPackets.ceiling_ren,width_ren;reflexivity. Qed.

Theorem allocate G W Q S Z
 (use:forall J f,mv G J f->forall T U N,derives J(bundle(rn f W)(rn f Q)(rn f S)T U N)->
  derives J(bill(rn f W)(rn f Q)T U N)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Allocation.tags G W);intros J f T mf tb tag.
 eapply(Allocation.tags J(rn f Q));intros I g U mg ub tags.
 eapply(Graph.allocate I(rn g(rn f W))(rn g(rn f Q))(rn g(rn f S)));intros L l ml N nb graph.
 pose(h:=fun i=>l(g(f i))).
 assert(m:mv G L h)by(intros A p;pose proof(ml _ (mg _ (mf _ p)))as q;rewrite !ArithmeticDomainSyntax.rename_formula_comp in q;exact q).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply(use L h m(rn l(rn g T))(rn l U)N).
 - unfold bundle;apply and_intro;[|apply and_intro].
   + pose proof(ml _ (mg _ tag))as a;rewrite ArithmeticDomainSyntax.rename_formula_comp,TagInductionRules.model_ren in a;
     rewrite ArithmeticEquality.rename_term_comp in a;rewrite ArithmeticEquality.rename_term_comp;exact a.
   + pose proof(ml _ tags)as a;rewrite TagInductionRules.model_ren,!ArithmeticEquality.rename_term_comp in a;exact a.
   + rewrite !ArithmeticEquality.rename_term_comp in graph;exact graph.
 - unfold bill;apply and_intro;[|apply and_intro].
   + pose proof(ml _ (mg _ tb))as a;change(le L(rn l(rn g T))(cap(rn l(rn g(Storage.ceiling(rn f W))))))in a;
     rewrite !TagPackets.ceiling_ren,!ArithmeticEquality.rename_term_comp in a;rewrite ArithmeticEquality.rename_term_comp;exact a.
   + pose proof(ml _ ub)as a;change(le L(rn l U)(cap(rn l(Storage.ceiling(rn g(rn f Q))))))in a;
     rewrite TagPackets.ceiling_ren,!ArithmeticEquality.rename_term_comp in a;exact a.
   + rewrite !ArithmeticEquality.rename_term_comp in nb;exact nb.
Qed.
Print Assumptions allocate.
