(** One recursive price for a retained lambda.  The body receives one more
    level for the shifted operand and one less for the original proof. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticShiftPolynomial
 ArithmeticArgumentPruning ArithmeticTypedSourceApplicationRules ArithmeticAdditionAssociativity
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticProductComparison ArithmeticNumeralDeductions.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptPassCertificateCost Require Double Nested Physical Renewal.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPricedReturn Require Shell.
From ManuscriptPricedCuts Require Cut.
From ManuscriptPricedOneConversion Require Lambda.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.

Local Abbreviation le G n m := (derives G (Le n m)).
Local Abbreviation Q := Double.ceiling.
Local Abbreviation key := Lambda.key.
Local Abbreviation rn := rename_term.
Local Abbreviation steps := Storage.steps.
Local Abbreviation moves := ArithmeticSourceModelWitnesses.extends.

Definition height d h := Add d (Mul (numeral 64) h).

Lemma successor G d h :
 derives G (Eq (height d (Succ h)) (steps 63 (height (Succ d) h))).
Proof.
 unfold height. eapply transitivity; [apply addition_right,arithmetic,multiplication_successor|].
 eapply transitivity; [apply symmetry,ArithmeticAdditionAssociativity.associative|].
 eapply transitivity; [apply (Double.append 64)|].
 do 63 apply successor; apply symmetry,ArithmeticSuccessorDeductions.left_successor.
Qed.

Lemma cut_room G d h : le G (Double.score d h) (height d h).
Proof.
 apply ArithmeticAdditionOrder.right_monotone,ArithmeticProductComparison.left_monotone,
   ArithmeticNumeralDeductions.order; lia.
Qed.

Lemma allowance G d h : le G d (height d h).
Proof. apply ArithmeticAdditionCancellation.extend_right. Qed.

Lemma descend G d h j (eq:derives G (Eq h (Succ j))) :
 le G (steps 63 (height (Succ d) j)) (height d h).
Proof.
 eapply right_equality; [|apply reflexive]; apply symmetry. eapply transitivity; [|apply successor].
 apply addition_right,multiplication_right,eq.
Qed.
Lemma source_fields G ca cb A b B k h
 (price : le G (key ca cb A b B k) (Q (Succ h))) :
 Install.fit G (Q h) [ca;cb;A;b;B;k].
Proof.
 pose proof (Double.pair_child G h (atom CAbstraction) (codes [ca;cb;A;b;B;k]) false price) as inside.
 assert (at_slot : forall i x, nth_error [ca;cb;A;b;B;k] i = Some x -> le G x (Q h)).
 { intros i x at_i; eapply transitive; [exact (Physical.field_le G _ i x at_i)|].
   eapply transitive; [apply Physical.mass_le|exact inside]. }
 repeat apply Conversion.cons_fit; first [exact (Conversion.nil_fit _ _) |
   exact (at_slot 0 _ eq_refl) | exact (at_slot 1 _ eq_refl) | exact (at_slot 2 _ eq_refl) |
   exact (at_slot 3 _ eq_refl) | exact (at_slot 4 _ eq_refl) | exact (at_slot 5 _ eq_refl)].
Qed.

Lemma child G ca cb A b B k h Z (price:le G (key ca cb A b B k) (Q h))
 (use : forall J f, moves G J f -> forall j, derives J (Eq (rn f h) (Succ j)) ->
        le J (rn f k) (Q j) -> derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply (Nested.peel G h (atom CAbstraction) (codes [ca;cb;A;b;B;k]) Z price).
 intros J f m j eq _ tail. apply (use J f m j eq).
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in tail.
 eapply transitive; [exact (Physical.field_le J (map (rn f) [ca;cb;A;b;B;k]) 5 _ eq_refl)|].
 eapply transitive; [apply Physical.mass_le|exact tail].
Qed.

(** The three cuts are the annotation at the current cutoff and the body
    and family under its successor.  The chosen child can come from any
    branch of the typing recursion. *)
Theorem rebuild G W R n u v ca cb A b B k A' b' B' q d h
 (raw:derives G (model W R (Succ W)))
 (lift:derives G (fact R (Succ W) Shift [Zero;u;v]))
 (annotation:derives G (fact R (Succ W) Substitute [n;u;A;A']))
 (body:derives G (fact R (Succ W) Substitute [Succ n;v;b;b']))
 (family:derives G (fact R (Succ W) Substitute [Succ n;v;B;B']))
 (active:le G u (Q d)) (old:le G (key ca cb A b B k) (Q (Succ h)))
 (selected:le G q (Q (height (Succ d) h))) :
 le G (key ca cb A' b' B' q) (Q (height d (Succ h))).
Proof.
 pose (fields := source_fields _ _ _ _ _ _ _ _ old).
 pose (raised := Nested.square G u d v active (ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw lift)).
 pose (fresh := Cut.accepted G W R n u A A' d h raw annotation active (fields A ltac:(cbn;tauto))).
 pose (term_cut := Cut.accepted G W R (Succ n) v b b' (Succ d) h raw body raised (fields b ltac:(cbn;tauto))).
 pose (type_cut := Cut.accepted G W R (Succ n) v B B' (Succ d) h raw family raised (fields B ltac:(cbn;tauto))).
 pose (next := height (Succ d) h).
 assert (room : le G (Q (Double.score (Succ d) h)) (Q next)) by (apply Double.mono,cut_room).
 assert (earlier : le G (Q (Double.score d h)) (Q (Double.score (Succ d) h))).
 { apply Double.mono,ArithmeticAdditionOrder.left_monotone,successor_right,reflexive. }
 assert (tags : le G (Q h) (Q next)).
 { eapply transitive; [apply Double.mono,Double.source|exact room]. }
 assert (slots : Install.fit G (Q next) [ca;cb;A';b';B';q]).
 { repeat apply Conversion.cons_fit; first [exact (Conversion.nil_fit _ _) | exact selected |
    exact (transitive _ _ _ _ term_cut room) | exact (transitive _ _ _ _ type_cut room)
    | exact (transitive _ _ _ _ fresh (transitive _ _ _ _ earlier room))
    | eapply transitive; [apply fields;cbn;tauto|exact tags]]. }
 pose (list_size := Shell.list_price G next _ slots).
 assert (built : le G (key ca cb A' b' B' q) (Q (steps 52 next))).
 { apply Double.join; [eapply transitive; [apply Shell.atom_price|apply (Double.bump 42)]|exact list_size]. }
 eapply right_equality; [unfold Double.ceiling; do 2 apply exponential; apply symmetry,successor|].
 exact (transitive _ _ _ _ built (Double.mono _ _ _ (Renewal.step_count G 52 63 next ltac:(lia)))).
Qed.
Print Assumptions child.
Print Assumptions rebuild.
