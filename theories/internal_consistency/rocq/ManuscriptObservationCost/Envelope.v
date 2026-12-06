(** Reallocate the two literal calls from one structural price. The price
    carries no observer, original, or cost model capacity. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticStructuralCallBounds.
From ManuscriptObservationCost Require Export ObservationTotal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition output_field k:=code_limit false k.
Definition call_width external k:=pair_term(numeral 32)(tuple_term(repeat(Add external(output_field k))5)).
Lemma common_limit G b p k (P:derives G(Le p k)):derives G(Le(code_limit b p)(output_field k)).
Proof. apply ArithmeticExponentLaws.monotone;destruct b;[eapply transitive;[apply base_mono,P|apply ArithmeticCallEnvelope.next_increases]|apply ArithmeticCallEnvelope.next_monotone,base_mono,P]. Qed.
Lemma price_in_limit G k:derives G(Le k(output_field k)).
Proof. unfold output_field,code_limit;cbn [exp_bound];eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply transitive;[|apply ArithmeticCallEnvelope.next_increases];unfold base;eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 unfold ArithmeticNumericEnvelopes.ambient;eapply transitive;[apply successor_right,reflexive|apply ArithmeticNumericEnvelopes.scale_lower].
Qed.
Lemma call_fits G z k o xs (L:length xs<=5)(B:forall x,In x xs->raw_fit G(Add z(output_field k))x):
 raw_fit G(call_width z k)(invoke o xs).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;destruct o;cbn;lia|apply tuple_room;assumption]. Qed.
Theorem output_calls G U K b a E t q d p k z (M:derives G(CostProgram.model U K))
 (P:derives G(ask K U(wt b q d p k)))(A:raw_fit G z a)(C:raw_fit G z E)(T:raw_fit G z t):
 derives G(And(Le(invoke(op false b)[a;E;t;q;d])(call_width z k))
              (Le(request(wt b q d p k))(call_width z k))).
Proof.
 pose proof(weight_bounds _ _ _ _ _ _ _ _ M P) as F;pose proof(and_right _ _ _ F) as W.
 pose proof(and_left _ _ _ W) as pk;pose proof(and_right _ _ _(and_right _ _ _(and_left _ _ _ F))) as Q.
 pose proof(and_right _ _ _(and_right _ _ _ W)) as D.
 pose proof(transitive _ _ _ _ (ceiling _ _ _ _ Q)(common_limit _ _ _ _ pk)) as qk.
 pose proof(transitive _ _ _ _ (ceiling _ _ _ _ D)(common_limit _ _ _ _ (reflexive G k))) as dk.
 pose proof(price_in_limit G k) as kk;pose proof(transitive _ _ _ _ pk kk) as pp.
 apply and_intro;apply call_fits;try (cbn;lia);intros x I;cbn [In snd wt] in I;
 let finish := ltac:(first[eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];eassumption|
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left];eassumption]) in
 destruct (Construct.term_eq_dec x a) as [->|Na];[solve[finish]|];
 destruct (Construct.term_eq_dec x E) as [->|Ne];[solve[finish]|];
 destruct (Construct.term_eq_dec x t) as [->|Nt];[solve[finish]|];
 destruct (Construct.term_eq_dec x q) as [->|Nq];[solve[finish]|];
 destruct (Construct.term_eq_dec x d) as [->|Nd];[solve[finish]|];
 destruct (Construct.term_eq_dec x p) as [->|Np];[solve[finish]|];
 destruct (Construct.term_eq_dec x k) as [->|Nk];[solve[finish]|exfalso;intuition congruence].
Qed.
Theorem allocate G V:derives G(BEx (ArithmeticFiniteSetActions.capacity(Succ(width V)))(assume(shift_term V)(Var 0))).
Proof. exact(build G(width V)). Qed.
Print Assumptions output_calls.
Print Assumptions allocate.
