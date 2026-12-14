(** A completed equality occurrence comparing two sorts determines their
    literal original indices. The two selected sites and the signed result
    can start in different raw and six-rule tables. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Import RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptSourceCoherence Require Untagged UntaggedView.
From ManuscriptUntaggedEquality Require Sites Family StagePacket StageShare.
From AgreementIntegration Require AgreementUniverseIndices AgreementProjectedRows AgreementRebase.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Lemma literal_sort G e n k v a (tables:derives G(Sites.tables e))(chosen:derives G(Sites.site e n(sort k)v a)):
 derives G(erases(e 4)(e 5)n(sort k)a).
Proof.
 assert(E:derives G(Eq v(sort k))).
 { pose(input:=fun _ :nat=>k).
   eapply(UntaggedView.at_form G(e 0)(e 1)DegreeProgram.universe input v _);[exact(and_left _ _ _ tables)|exact(and_left _ _ _ chosen)|].
   intros J f b m field out _;change(derives J(Eq(rn f v)(rn f(TypingProgram.sort k))));unfold TypingProgram.sort;rewrite ArithmeticArgumentPruning.unary_rename.
   exact(transitivity _ _ _ _ (symmetry _ _ _ out)field). }
 exact(ErasureFunctionViews.transport_input _ _ _ _ _ _ _ _ (eq_reflexivity _ _) E(and_left _ _ _(and_right _ _ _ chosen))).
Qed.

Lemma receive G e p z n x y (fund:AgreementProjectedRows.supply G p)
 (raw_room:derives G(Le z(p 2)))(six_room:derives G(Le z(p 0)))(packet:derives G(StagePacket.packet e z n x y)):
 derives G(Family.family e(p 0)(p 1)(p 0)n x y).
Proof.
 eapply StagePacket.take;[exact packet|].
 intros J f m a bounds state;rewrite Family.family_ren.
 pose(P:=AgreementProjectedRows.move G J f p m fund).
 exact(StageShare.share _ _ _ _ _ _ _ _ _ _ (AgreementProjectedRows.original _ _ P)(AgreementProjectedRows.source _ _ P)
  (transitive _ _ _ _(bounds 0 ltac:(lia))(m _ raw_room))(transitive _ _ _ _(bounds 2 ltac:(lia))(m _ six_room))state).
Qed.

Theorem at_sites G e p z n k l v a w b
 (tables:derives G(Sites.tables e))(fund:AgreementProjectedRows.supply G p)
 (raw_room:derives G(Le z(p 2)))(six_room:derives G(Le z(p 0)))
 (site_raw:derives G(Le(e 2)(p 2)))(site_six:derives G(Le(e 4)(p 0)))
 (packet:derives G(StagePacket.packet e z n(sort k)(sort l)))
 (left:derives G(Sites.site e n(sort k)v a))(right:derives G(Sites.site e n(sort l)w b)):
 derives G(Eq k l).
Proof.
 pose(family:=receive _ _ _ _ _ _ _ fund raw_room six_room packet).
 pose(path:=Family.specialize _ _ _ _ _ _ _ _ _ _ _ _ family left right).
 pose(copy:=fun op xs=>AgreementRebase.store G (e 2)(e 3)(e 4)(e 5)(p 2)(p 3)(p 0)(p 1)op xs
   (and_left _ _ _(and_right _ _ _ tables))(AgreementProjectedRows.original _ _ fund)site_raw
   (and_right _ _ _(and_right _ _ _ tables))(AgreementProjectedRows.source _ _ fund)site_six).
 pose(L:=copy _ _ (literal_sort _ _ _ _ _ _ tables left)).
 pose(R:=copy _ _ (literal_sort _ _ _ _ _ _ tables right)).
 eapply Sites.take;[exact path|]. intros J f q m _ row.
 pose proof(m _ L)as A;pose proof(m _ R)as B;rewrite !fact_rename in A,B.
 cbn[map]in A,B;unfold TypingProgram.sort in A,B;rewrite !ArithmeticArgumentPruning.unary_rename in A,B.
 exact(AgreementUniverseIndices.sort_indices J _ _ _ _ _ _ q(AgreementProjectedRows.move G J f p m fund) A B row).
Qed.
Print Assumptions literal_sort.
Print Assumptions at_sites.
