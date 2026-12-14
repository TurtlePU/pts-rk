(** Select all three formations on exactly the physical wires of the
    generated principal product, including its genuine maximum numeral. *)
From Stdlib Require Import List.
From ManuscriptFinalApplication Require Parts.
From ManuscriptFullCutOperator Require Rows.
From ManuscriptWholePair Require Schema.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationGraph Require Children.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptSourceTyping Require FormationSites.
From ManuscriptArithmeticDecoration Require TagInduction SubjectTags Storage RuleStorage TagPackets.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptArithmeticElaboration Require LeafOccurrence.
From ManuscriptShiftChoice Require Grade.
From ManuscriptFinalChild Require Select.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation tr:=Schema.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation sel G e := (FormationChoice.selected G(tr e)(e 1)).
Local Abbreviation ready G e :=(RuleStorage.ready G(tr e 0)(e 1)).
Local Abbreviation pi:=(binary TPi).
Local Arguments Parts.child {G e a b w}.
Local Arguments Parts.nat_rank {G e a b w}.
Local Arguments Parts.lower {G e a b w}.
Local Arguments Parts.horizon {G e a b w}.
Local Arguments Parts.parent {G e a b w}.
Local Arguments Parts.measured {G e a b w}.
Local Arguments Parts.parent_rank {G e a b w}.

Record leaf G e a w k x m:Type:=Leaf {
 tag:ready G e(Parts.ix k w)x m;
 chosen:sel G e(Parts.depth k a w)(Parts.ctx k a)(Parts.body k a)x(Parts.grade k w)
}.
Lemma take G e a b w k Z(world:Schema.world G e)(data:Parts.data G e a b w)
 (go:forall J f,mv G J f->forall x m,leaf J(act f e)(act f a)(act f w)k x m->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(main:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 pose(pkt:=TagInduction.typing _ _ _ _ _ _ _ _ _ main(Agreement.tagger _ _ _ world)(Parts.child data k)).
 eapply(Children.open_below _ _ _ _ _ _ (Parts.lower data k));intros J f h m lt ht.
 pose proof(m _ pkt)as pk;rewrite TagPackets.packet_ren in pk.
 eapply(TagPackets.open_packet _ _ _ _ _ pk);intros I g mg x l seen.
 pose(both:=Select.compose _ _ _ _ _ m mg). set(fg:=fun i=>g(f i)).
 pose(fields:=Parts.moved _ _ fg _ _ _ _ both data).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;apply(go I fg both x l).
 assert(tag:ready I(act fg e)(Parts.ix k(act fg w))x l).
 { rewrite !ArithmeticEquality.rename_term_comp in seen;exact seen. }
 constructor;[exact tag|].
 refine(FormationChoice.Select _ _ _ _ _ _ _ _ _ _ _ (rn g h)
  (and_intro _ _ _ (Parts.child fields k)(and_intro _ _ _ (Parts.nat_rank fields k)(LeafOccurrence.formula_of _ _ _ _ _ _ tag))) _ _).
 - pose proof(mg _ ht)as H;unfold Depth.tree in H;rewrite DepthView.row_ren in H. rewrite !ArithmeticEquality.rename_term_comp in H;exact H.
 - pose(hcap:=ArithmeticOrderDeductions.transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _ lt)(m _ (Parts.horizon data))).
   pose proof(mg _ hcap)as cap;cbn [rename_formula] in cap;rewrite ArithmeticEquality.rename_term_comp in cap;exact cap.
Qed.
Lemma move G J f e a w k x l(m:mv G J f)(v:leaf G e a w k x l):
 leaf J(act f e)(act f a)(act f w)k(rn f x)(rn f l).
Proof.
 destruct v as [tag choice].
 pose proof(m _ (LeafOccurrence.formula_of _ _ _ _ _ _ tag))as p;rewrite TagPackets.formula_ren in p.
 constructor.
 - constructor;[exact(and_left _ _ _ p)|exact(and_left _ _ _(and_right _ _ _ p))|exact(and_right _ _ _(and_right _ _ _ p))].
 - pose(ch:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m choice).
   destruct k;[unfold Parts.ctx in ch;rewrite ArithmeticBinaryConstructors.binary_rename in ch|];exact ch.
Qed.
Definition principal G e a w A B:=sel G e(a 0)(a 1)(pi(a 4)(a 5))(TypingProgram.prod(w 2)(w 3)A B)(w 8).
Theorem product G e a b w A la B lb(world:Schema.world G e)(data:Parts.data G e a b w)
 (left:leaf G e a w false A la)(right:leaf G e a w true B lb):principal G e a w A B.
Proof.
 pose(v:=FormationSites.product_source (Rows.registers a w)(w 6)(w 7) A la B lb).
 pose(parcel:=RuleStorage.seal G(tr e 0)(e 1)SubjectTags.product_case v (Agreement.tagger _ _ _ world)
  (Payment.within _ _ _ _ _ 0(Parts.parent data))(tag _ _ _ _ _ _ _ left,tag _ _ _ _ _ _ _ right)).
 refine(FormationChoice.Select _ _ _ _ _ _ _ _ (Parts.code a w)(w 9)SubjectTags.zero_sort(Succ(b 7))
  (and_intro _ _ _(Parts.parent data)(and_intro _ _ _(Parts.parent_rank data)(LeafOccurrence.formula_of _ _ _ _ _ _ parcel)))
  (Parts.measured data)(Parts.horizon data)).
Qed.
Print Assumptions take.
Print Assumptions product.
