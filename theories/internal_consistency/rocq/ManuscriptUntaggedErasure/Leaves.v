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
Lemma next_depth G e n (h:derives G(Le n(A e))):derives G(Le(Succ n)(B e)).
Proof. exact(Workspace.pay G(Succ(Var 0))(fun _=>n)(A e) ltac:(cbn;lia)(fun _=>h)). Qed.
Definition fixed_digit G e j (h:j<=3)(M:derives G(models e)):derives G(fact(e 6)(Succ(e 5))Natural[nc j;numeral j]):=
 ChurchScope.digit G(B e)(e 5)(e 6)(raw _ _ M)(raw_room _ _ M)j h.
Lemma dummy_scope G e n (M:derives G(models e))(depth:derives G(Le n(B e))):derives G(sc(e 5)(e 6)n dummy).
Proof. exact(ChurchScope.numeral_sort _ (B e)_ _(raw _ _ M)(raw_room _ _ M)n(nc 2)(numeral 2) depth(dummy_price _ e)(fixed_digit _ _ 2 ltac:(lia) M)). Qed.
Lemma variable G e n a i (M:derives G(models e))(S:derives G(sc(e 1)(e 2)n(var a)))
 (N:derives G(fact(e 2)(Succ(e 1))Natural[a;i])):derives G(result e n(var a)(var a)).
Proof.
 pose(guard:=ArithmeticScopeViews.variable_bound _ _ _ _ _ _ (source_raw _ _ M)S N).
 pose(p:=fun j=>nth j[n;a;i]Zero).
 assert(bounds:Workspace.small G p(B e)).
 { unfold p;intros [|[|[|j]]];[apply(promote _ e),(original_field _ e _ _ 0 S)|
  apply(promote _ e),(original_field _ e _ _ 0 N)|apply(promote _ e),(original_field _ e _ _ 1 N)|destruct j;apply zero]. }
 apply(store _ _ _ _ _ (var a)),and_intro.
 - eapply(Services.install G e erase_var p);[cbn;auto|exact M|exact bounds|apply eq_reflexivity|
   exact(and_intro _ _ _(copy _ _ _ _ M N)(eq_reflexivity _ _))|exact guard|exact(promote _ e _ (original_field _ e _ _ 1 S))|exact(promote _ e _ (original_field _ e _ _ 1 S))].
 - apply and_intro;[exact(copy _ _ _ _ M S)|apply Storage.raw,reflexive].
Qed.
Local Lemma sort_at G e n a i high (M:derives G(models e))(D:derives G(sc(e 1)(e 2)n(sort a)))
 (N:derives G(fact(e 2)(Succ(e 1))Natural[a;i]))(digit:derives G(fact(e 6)(Succ(e 5))Natural[high;plus3 i]))
 (price:derives G(ArithmeticPairEnvelope.envelope(ArithmeticNumericEnvelopes.ambient(plus3 i))high))
 (hb:derives G(Le high(B e))):derives G(result e n(sort a)(sort a)).
Proof.
 pose(val:=ArithmeticNumericFiniteModel.natural_value_bound _ _ _ _ _(source_raw _ _ M)(l _ _ _ N)(r _ _ _ N)).
 pose(paid:=ErasureStorage.sort_paid G a i high val price).
 pose(n0:=original_field _ e _ _ 0 D).
 pose(depth:=next_depth _ e _ n0).
 pose(limit:=promote _ e _ (paid_bound _ _ (e 3)_ _ (Payment.within _ _ _ _ _ 1 D) paid)).
 pose(p:=fun j=>nth j[n;a;i;high]Zero).
 assert(bounds:Workspace.small G p(B e)).
 { unfold p;intros [|[|[|[|j]]]];[exact(promote _ e _ n0)|apply(promote _ e),(original_field _ e _ _ 0 N)|
   apply(promote _ e),(original_field _ e _ _ 1 N)|exact hb|destruct j;apply zero]. }
 apply(store _ _ _ _ _ (universe high)),and_intro.
 - eapply(Services.install G e erase_sort p);[cbn;auto|exact M|exact bounds|apply eq_reflexivity| |apply eq_reflexivity|exact(promote _ e _ (original_field _ e _ _ 1 D))|exact limit].
   exact(and_intro _ _ _ (copy _ _ _ _ M N)(and_intro _ _ _ digit(eq_reflexivity _ _))).
 - apply and_intro;[|exact paid].
   pose(filler:=dummy_scope _ e _ M depth).
   exact(ChurchScope.tuple_row G(B e)_ _(raw _ _ M)(raw_room _ _ M)n(nc 1) high(nc 3)dummy dummy
    (numeral 1)(plus3 i)(numeral 3)depth limit (fixed_digit _ _ 1 ltac:(lia) M)digit(fixed_digit _ _ 3 ltac:(lia) M)filler filler).
Qed.
Theorem sort_row G e n a i (M:derives G(models e))(D:derives G(sc(e 1)(e 2)n(sort a)))
 (N:derives G(fact(e 2)(Succ(e 1))Natural[a;i])):derives G(result e n(sort a)(sort a)).
Proof.
 eapply(Services.numeric _ e i _ M (original_field _ e _ _ 1 N));intros J f move high env num hb.
 rewrite result_ren;unfold sort;rewrite ArithmeticArgumentPruning.unary_rename.
 pose proof(move _ M)as md;rewrite models_ren in md.
 pose proof(move _ D)as scope;rewrite sc_ren in scope;unfold sort in scope;rewrite ArithmeticArgumentPruning.unary_rename in scope.
 pose proof(move _ N)as orig;rewrite fact_rename in orig.
 exact(sort_at _ _ _ _ _ _ md scope orig num env hb).
Qed.
