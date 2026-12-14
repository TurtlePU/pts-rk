(** Read one edge using its decoded state digits, then compare any two
    adjacent reads on that tape. All six shared fields agree in EA. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticSourceModelWitnesses ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFiniteComprehension ArithmeticTowerRowSyntax
 ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.
From ManuscriptPassRounds Require Export RoundRun.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition physical e T i a:=And(digit T(Succ(e 1))i(record_code a))
 (And(digit T(Succ(e 1))(Succ i)(record_code(offset 6 a)))
 (edge_fields e i(record_code a)(record_code(offset 6 a))a)).
Definition template:=physical(tailvars 15)(Var 13)(Var 14)Var.
Definition view e T i:=locals 13(pool e)template[T;i]e.
Lemma exact_row e T i a:RoundLogic.call template(front 13 a++[T;i])e=physical e T i a.
Proof. unfold RoundLogic.call,template,physical;cbn [subst_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,edge_sub,!record_sub;reflexivity. Qed.
Lemma view_ren e T i f:rename_formula f(view e T i)=view(mapped(rn f)e)(rn f T)(rn f i).
Proof. unfold view;rewrite locals_ren;reflexivity. Qed.
Lemma store G e T i x y a (B:forall j,j<13->derives G(Le(a j)(pool e)))(D:derives G(digit T(Succ(e 1))i x))
 (D':derives G(digit T(Succ(e 1))(Succ i)y))(H:derives G(edge_fields e i x y a)):derives G(view e T i).
Proof.
 apply(introduce _ 13 _ template [T;i] e a B);rewrite exact_row.
 apply and_intro;[exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ (and_left _ _ _ H) D)|apply and_intro].
 - exact(ArithmeticFiniteComprehension.value_equality _ _ _ _ _ _ (and_left _ _ _ (and_right _ _ _ H)) D').
 - apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|exact(and_right _ _ _ (and_right _ _ _ H))]].
Qed.
Lemma from_digits G e T i x y (D:derives G(pair_row edge_code x y T(e 1)i e)):derives G(view e T i).
Proof.
 pose proof(and_right _ _ _ (and_right _ _ _ D))as A;rewrite edge_call in A.
 eapply(open_edge _ _ _ _ _ _ A);intros J f m a B H;rewrite view_ren.
 pose proof(m _ (and_left _ _ _ D))as x0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in x0.
 pose proof(m _ (and_left _ _ _ (and_right _ _ _ D)))as y0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in y0.
 exact(store _ _ _ _ _ _ _ B x0 y0 H).
Qed.
Theorem at_round G e T n x i (P:derives G(intact edge_code T(e 1)(e 2)n x e))(I:derives G(Le(Succ i)n)):derives G(view e T i).
Proof. eapply(read_line _ _ _ _ _ _ _ (round_at _ _ _ _ _ _ P I)).
 intros J f m a b A B D;rewrite view_ren;exact(from_digits _ _ _ _ _ _ D). Qed.
Definition open_view G e T i Z (V:derives G(view e T i))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall a,
 derives J(physical(mapped(rn f)e)(rn f T)(rn f i)a)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate _ 13 _ template [T;i] e _ V);intros J f m a B P;cbn [map] in P;rewrite exact_row in P;exact(go _ _ m _ P). Qed.
Lemma component G a b j (j6:j<6)(E:derives G(Eq(record_code a)(record_code b))):derives G(Eq(a j)(b j)).
Proof.
 let rec project h:=first[exact(ArithmeticPairDeductions.first _ _ _ _ _ h)|
   let k:=constr:(ArithmeticPairDeductions.second _ _ _ _ _ h) in project k] in
 destruct j as [|[|[|[|[|[|j]]]]]];try lia;project E.
Qed.
Theorem shared_field G e T i a b j (J:j<6)(A:derives G(physical e T i a))(B:derives G(physical e T(Succ i)b)):
 derives G(Eq(offset 6 a j)(b j)).
Proof. apply component;[exact J|]. exact(ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _
 (and_left _ _ _ (and_right _ _ _ A))(and_left _ _ _ B)). Qed.
Definition balance G e T i a (A:derives G(physical e T i a)):derives G(Eq(e 0)(Add(Succ i)(a 12))).
Proof. exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ A))))). Qed.
Theorem descending G e T i a b (A:derives G(physical e T i a))(B:derives G(physical e T(Succ i)b)):
 derives G(Eq(Add(e 8)(a 12))(Succ(Add(e 8)(b 12)))).
Proof.
 eapply transitivity;[apply addition_right|apply arithmetic,addition_successor].
 apply(ArithmeticAdditionCancellation.cancel_left _ _ _ (Succ i)).
 eapply transitivity;[apply symmetry;exact(balance _ _ _ _ _ A)|].
 eapply transitivity;[exact(balance _ _ _ _ _ B)|].
 eapply transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply symmetry,arithmetic,addition_successor].
Qed.
Theorem final_degree G e T i a (A:derives G(physical e T i a))(last:derives G(Eq(e 0)(Succ i))):
 derives G(Eq(Add(e 8)(a 12))(e 8)).
Proof.
 eapply transitivity;[apply addition_right|apply arithmetic,addition_zero].
 apply(ArithmeticAdditionCancellation.cancel_left _ _ _ (Succ i)).
 eapply transitivity;[apply symmetry;exact(balance _ _ _ _ _ A)|].
 eapply transitivity;[exact last|apply symmetry,arithmetic,addition_zero].
Qed.
Print Assumptions at_round.
Print Assumptions shared_field.
Print Assumptions descending.
Print Assumptions final_degree.
