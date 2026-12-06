From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes ArithmeticCheckerFacts ArithmeticCheckerProgram
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticBinaryConstructors ArithmeticFactTransport
 ArithmeticTermTowerBounds ArithmeticNumericFiniteModel ArithmeticArgumentPruning ArithmeticNumericEnvelopes ArithmeticPairSquaring ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import Workspace RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptSourceCoherence Require Untagged UntaggedNodes UntaggedView.
From ManuscriptUntaggedErasure Require Import Window Services ChurchScope ErasureStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation l:=and_left. Local Abbreviation r:=and_right.
From ManuscriptUntaggedErasure Require Import Nodes Product.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Definition entry e q (a:env):=And(models e)(And(sc(e 1)(e 2)(a 0)(input q a))
 (And(Untagged.row(e 3)(e 4)(a 1)(a 3))(Untagged.row(e 3)(e 4)(a 2)(a 4)))).
Lemma entry_ren e q a f:rename_formula f(entry e q a)=entry(act f e)q(act f a).
Proof. unfold entry;cbn [rename_formula];rewrite models_ren,sc_ren,!UntaggedView.row_ren;unfold input;rewrite ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition fields7 (a:env) w z j:=nth j[a 0;a 1;a 2;a 3;a 4;w;z]Zero.
Lemma written G e q a w z (F:derives G(entry e q a))
 (L:derives G(ready e(a 0)(a 1)(a 3)w))(R:derives G(ready e(next q(a 0))(a 2)(a 4)z)):derives G(answer q e a).
Proof.
 pose(M:=l _ _ _ F);pose(S:=l _ _ _(r _ _ _ F));pose(T:=r _ _ _(r _ _ _ F)).
 pose(child:=ArithmeticScopeViews.node_children G q _ _ _ (a 1)(a 2)(source_raw _ _ M)S).
 pose(left:=l _ _ _ child);pose(right:=r _ _ _ child).
 assert(C:site G e q(fields7 a w z)).
 { constructor;[exact M|exact(original_field _ e _ _ 0 S)|exact(Payment.within _ _ _ _ _ 1 S)| |exact L|exact R].
   unfold fields7;intros [|[|[|[|[|[|[|j]]]]]]];cbn [nth];[exact(original_field _ e _ _ 0 S)|exact(original_field _ e _ _ 1 left)|
   exact(original_field _ e _ _ 1 right)|exact(tag_field _ e _ _ (l _ _ _ T))|exact(tag_field _ e _ _ (r _ _ _ T))|
   exact(value _ e _ _ _ _ left L)|exact(value _ e _ _ _ _ right R)|destruct j;apply zero]. }
 destruct q;[exact(Product.product _ _ _ C)|exact(Nodes.lambda _ _ _ C)|exact(Nodes.application _ _ _ C)].
Qed.
Theorem both_rows G e q a (F:derives G(entry e q a))(L:derives G(result e(a 0)(a 1)(a 3)))
 (R:derives G(result e(next q(a 0))(a 2)(a 4))):derives G(answer q e a).
Proof.
 eapply(open_result _ _ _ _ _ _ L);intros J f move w left.
 pose proof(move _ R)as rr;rewrite result_ren,ArithmeticBinaryConstructors.next_rename in rr.
 pose proof(move _ F)as fr;rewrite entry_ren in fr;rewrite answer_ren.
 eapply(open_result _ _ _ _ _ _ rr);intros K g more z right;rewrite answer_ren.
 pose proof(more _ fr)as frame;rewrite entry_ren in frame.
 pose proof(more _ left)as ready0;rewrite ready_ren in ready0.
 rewrite ArithmeticBinaryConstructors.next_rename in right.
 exact(written K _ q _ (rn g w) z frame ready0 right).
Qed.
