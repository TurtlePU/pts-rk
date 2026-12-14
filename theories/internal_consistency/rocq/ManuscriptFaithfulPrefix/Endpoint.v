From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticBoundedDigitSubstitution ArithmeticAdditionCancellation.
From SourceInduction Require SourceLengths OriginalPackets.
From ManuscriptFormationOperator Require Tiles Reserve.
From ManuscriptFundedBoard Require Three.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptWeakPrice Require Price.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence Allocation.
From ManuscriptArithmeticDecoration Require TagInductionRules Storage TagPackets.
From ManuscriptFormedBinder Require Agreement.
From ManuscriptHeightEquality Require TraceEntry Resources.
From ManuscriptShiftChoice Require Grade.
From ManuscriptLookupFull Require Rows.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptLookupExtension Require Step.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptFaithfulPrefix Require Stage Board Fixed Select Offer.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation cap W:=(ArithmeticFiniteSetActions.capacity(Succ W)).
Lemma payable G q z (fee:le G(it Price.scope_levels q)z):
 (le G q z*le G(ArithmeticScopeCarrier.scope_limit q)z*le G(cap q)z*
 le G(cap(Workspace.price q))z*le G(cap(Storage.ceiling q))z)%type.
Proof.
 split;[split;[split;[split|]|]|].
 { exact(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing _ G q)fee). }
 all:let E:=match goal with |-derives _ (Le ?s _) =>eval pattern q in s end in
 let fn:=match E with ?fn _=>fn end in
 eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound (fn(Var 0)) G(fun _=>q)q(fun _=>reflexive G q))|];
 refine (transitive G _ (it Price.scope_levels q) z _ fee);apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma stage_ren e d D X c l q f:rename_formula f(Stage.data e d D X c l q)=
 Stage.data(act f e)(rn f d)(rn f D)(rn f X)(rn f c)(rn f l)(rn f q).
Proof. unfold Stage.data;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,SourceLengths.index_ren,
 ArithmeticTermTowerBounds.iterate_rename,Reserve.moved;reflexivity. Qed.
Lemma installed G t tags d D X c l q R H K (world:Agreement.trace G t tags)
 (length:le G l(Stage.bound t))(stage:derives G(Stage.data t d D X c l q))
 (src:derives G(raw q R))(dim:derives G(Depth.model(Workspace.price q)H))
 (tagger:derives G(Rows.tags q K))(r:le G R(cap q))(h:le G H(cap(Workspace.price q)))(k:le G K(cap(Storage.ceiling q))):
 derives G(Offer.result t tags d D X c).
Proof.
 pose(rem:=and_right _ _ _ stage);pose(last:=and_right _ _ _ rem);pose(fee:=and_left _ _ _ last).
 destruct(payable _ _ _ fee)as [[[[qz scope]rfee]hfee]kfee].
 pose(entry:=Agreement.entry _ _ _ world);pose(banks:=and_left _ _ _(and_right _ _ _ entry)).
 assert(vfit:le G(Workspace.price q)(t 18)).
 { eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact qz|]. do 7 eapply and_right;exact entry. }
 set(e:=Fixed.params t tags q R H K d D X c).
 assert(md:derives G(Select.models e)).
 { exact(and_intro _ _ _ src(and_intro _ _ _ dim(and_intro _ _ _ tagger(and_intro _ _ _
 (Resources.original _ _ banks)(and_intro _ _ _ (Resources.depth _ _ banks)
 (and_intro _ _ _ (Agreement.tagger _ _ _ world)(and_intro _ _ _ scope vfit))))))). }
 apply(Offer.put _ _ _ _ _ _ _ l q R H K length qz(transitive _ _ _ _ r rfee)(transitive _ _ _ _ h hfee)(transitive _ _ _ _ k kfee)).
 apply and_intro;[exact(and_intro _ _ _ (and_left _ _ _ stage)(and_intro _ _ _ (and_left _ _ _ rem)fee))|].
 exact(and_intro _ _ _ md(Select.at_board _ e md(and_right _ _ _ last))).
Qed.
Theorem from_stage G t tags d D X c (world:Agreement.trace G t tags)(old:derives G(Stage.packet t d D X c)):
 derives G(Offer.result t tags d D X c).
Proof.
 eapply(RoundLogic.eliminate _ 2 _ _ _ _ _ old);intros J f m v fits data;cbn [map]in data;rewrite Stage.literal in data.
 rewrite Offer.moved;set(q:=v 1);set(l:=v 0).
 eapply(Tiles.open_tables J q(Workspace.price q)Zero);intros I g more R H O r h tab.
 rewrite Offer.moved;unfold Workspace.price in h,tab;rewrite ArithmeticTermTowerBounds.iterate_rename in h,tab.
 eapply(Allocation.tags I(rn g q));intros L u K move k tagger;rewrite Offer.moved.
 pose proof(more _ data)as d1;rewrite stage_ren in d1;pose proof(move _ d1)as d2;rewrite stage_ren in d2.
 pose proof(move _ tab)as tables;unfold Three.models in tables;cbn[rename_formula]in tables;rewrite model_rename,Depth.model_ren in tables.
 unfold Workspace.price in tables;rewrite ArithmeticTermTowerBounds.iterate_rename in tables.
 pose proof(move _ r)as r';pose proof(move _ h)as h';unfold Workspace.price in h';cbn[rename_formula]in r',h'.
 change(le L(rn u H)(cap(rn u(it 256(rn g q)))))in h';rewrite ArithmeticTermTowerBounds.iterate_rename in h'.
 apply(installed _ _ _ _ _ _ _ (rn u(rn g l))(rn u(rn g q)) (rn u R)(rn u H)K
 (Grade.trace_move _ _ _ _ _ move(Grade.trace_move _ _ _ _ _ more(Grade.trace_move _ _ _ _ _ m world)))).
 - exact(move _ (more _ (fits 0 ltac:(lia)))).
 - exact d2.
 - exact(and_left _ _ _ tables).
 - exact(and_left _ _ _(and_right _ _ _ tables)).
 - exact tagger.
 - exact r'.
 - exact h'.
 - exact k.
Qed.
Theorem from_extension G t tags a c i X (world:Agreement.trace G t tags)
 (parent:derives G(fact(t 21)(Succ(t 20))Tree[Step.parent a c;RuleGraph.label RuleGraph.extend a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(Step.parent a c)))
 (decl:derives G(fact(t 21)(Succ(t 20))Tree[c;Physical.declaration a]))
 (tail:derives G(fact(t 21)(Succ(t 20))Lookup[a 1;i;X])):
 derives G(Offer.result t tags(a 0)(a 1)X c).
Proof. exact(from_stage _ _ _ _ _ _ _ world(Board.from_extension _ _ _ _ _ _ (Agreement.entry _ _ _ world)parent occ decl tail)). Qed.
Print Assumptions from_extension.
