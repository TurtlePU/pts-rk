(** A single elementary ceiling on the actual four observer witnesses
    suffices for every Church-universe term in a prescribed syntax window. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticMultiplicationOrder ArithmeticFiniteSetActions ArithmeticSuccessorDeductions ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticStructuralCallBounds ArithmeticBinaryConstructors ArithmeticNumericConstructors.
From ManuscriptArithmeticTerminal Require Import FreshTest FreshTable SortObservation MarkerPrice Observability.
From ManuscriptArithmeticTransport Require Import BoundedObservation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Lemma recipe_order G i j r (B:derives G(Le i j)):derives G(Le (emit i r)(emit j r)).
Proof.
 induction r;cbn [emit];repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone|
 apply ArithmeticAdditionOrder.monotone].
Qed.
Lemma size_order G i j (B:derives G(Le i j)):derives G(Le (needed i)(needed j)).
Proof. rewrite !exact_budget;apply recipe_order,B. Qed.
Lemma cap_order G i j (B:derives G(Le i j)):derives G(Le (cap (Succ i)) (cap (Succ j))).
Proof. apply ArithmeticExponentLaws.monotone,ArithmeticMultiplicationOrder.right_monotone,
 ArithmeticSuccessorDeductions.successor_monotone,B. Qed.
Lemma covers G i:derives G(Le i (cap (Succ i))).
Proof. eapply transitive;[apply successor_right,reflexive|].
 eapply transitive;[apply ArithmeticDigitBounds.product_lower,successor_right,reflexive|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower. Qed.
Definition ceiling i:=Add (cap (Succ index_table)) (cap (Succ (needed i))).
Lemma ceiling_order G i j (B:derives G(Le i j)):derives G(Le (ceiling i)(ceiling j)).
Proof. apply ArithmeticAdditionOrder.right_monotone,cap_order,size_order,B. Qed.
Lemma ceiling_ren i f:rn f(ceiling i)=ceiling (rn f i).
Proof. unfold ceiling,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite price_ren;reflexivity. Qed.
Lemma marker_field G i:derives G(Le i (sort_input i)).
Proof.
 unfold sort_input,SortObservation.tuple;cbn [apply_fields].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound].
 do 3 (eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound]).
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound].
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound.
Qed.
Lemma collect G W V R H t (rb:derives G(Le R (cap (Succ W)))) (hb:derives G(Le H (cap (Succ V))))
 (rows:derives G(supports W R V H t)):derives G(within (Add (cap (Succ W)) (cap (Succ V))) t).
Proof.
 apply (BoundedObservation.witness G _ t W R V H);[|exact rows].
 intros [|[|[|[|k]]]] l;try lia;cbn [nth].
 - eapply transitive;[exact hb|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[apply covers|apply ArithmeticDigitBounds.extend_left].
 - eapply transitive;[exact rb|apply ArithmeticAdditionCancellation.extend_right].
 - eapply transitive;[apply covers|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Local Opaque FreshTest.needed FreshTest.index_table ArithmeticFiniteSetActions.capacity.
Lemma with_raw G i R (raw:derives G(ArithmeticCheckerFacts.model index_table R (Succ index_table)))
 (rb:derives G(Le R (cap (Succ index_table)))) (T:derives G(FreshTable.test i R)):
 derives G(within (ceiling i) (sort_input i)).
Proof.
 eapply ex_elim;[exact T|]. unfold shift_formula;rewrite within_ren,ceiling_ren,sort_ren.
 pose proof (renaming _ _ S raw) as m;rewrite ArithmeticCheckerFacts.model_rename in m.
 pose proof (renaming _ _ S rb) as b.
 match goal with |- derives (?A::?C) _ => pose proof (here C A) as entry end.
 pose proof (and_left _ _ _ entry) as hb;pose proof (and_right _ _ _ entry) as obs.
 assert (shift_price:sh (needed i)=needed (sh i)) by exact (price_ren i S).
 lazymatch goal with |- derives ?J _ => change (derives J (within (ceiling (sh i)) (sort_input (sh i)))) end.
 unfold ceiling;rewrite <-shift_price.
 eapply (collect _ index_table (sh (needed i)) (sh R) (Var 0) (sort_input (sh i))).
 - apply under;exact b.
 - exact hb.
 - apply and_intro;[apply under;exact m|]. apply and_intro.
   + eapply ArithmeticNumericConstructors.zero;[apply under;exact m|apply reflexive].
   + apply and_intro;[exact (and_left _ _ _ obs)|exact (and_left _ _ _ (and_right _ _ _ obs))].
Qed.
Theorem universe G i:derives G(within (ceiling i) (sort_input i)).
Proof.
 eapply ex_elim;[exact (FreshTable.construct G i)|]. unfold shift_formula;rewrite within_ren,ceiling_ren,sort_ren.
 match goal with |- derives (?A::?C) _ => pose proof (here C A) as E end.
 eapply with_raw;[exact (and_left _ _ _ (and_right _ _ _ E))|exact (and_left _ _ _ E)|exact (and_right _ _ _ (and_right _ _ _ E))].
Qed.
Theorem window G V i (room:derives G(Le (sort_input i) V)):derives G(within (ceiling V) (sort_input i)).
Proof. eapply BoundedObservation.weaken;[apply ceiling_order;eapply transitive;[apply marker_field|exact room]|apply universe]. Qed.
Print Assumptions window.
