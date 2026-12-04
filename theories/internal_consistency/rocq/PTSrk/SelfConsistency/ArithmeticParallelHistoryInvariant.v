(** Every suffix of a literal pass history preserves a bounded test closed
    under its actual pass table. The induction is on the remaining rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalHistoryTraversal ArithmeticNormalHistoryNodeSyntax ArithmeticWorkerBodyParallelProgram ArithmeticParallelHistoryInvariantSyntax ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticParallelHistoryInvariant.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticParallelHistoryInvariantSyntax.ArithmeticParallelHistoryInvariantSyntax.
Definition law P u v:=Imp (accepted P u v) (Imp (check (test_at P) u) (check (test_at P) v)).
Definition after P u:=All (law (ren S P) (shift_term u) (Var 0)).
Definition closure P:=All (after (ren S P) (Var 0)).
Lemma law_rename P x y f:rename_formula f (law P x y)=law (ren f P) (rename_term f x) (rename_term f y).
Proof. unfold law,accepted;cbn [rename_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_rename,!check_rename;reflexivity. Qed.
Lemma law_subst P x y f:subst_formula f (law P x y)=law (sub f P) (subst_term f x) (subst_term f y).
Proof. unfold law,accepted;cbn [subst_formula];rewrite ArithmeticWorkerBodyParallelProgram.pass_subst,!check_subst;reflexivity. Qed.
Lemma after_rename P x f:rename_formula f (after P x)=after (ren f P) (rename_term f x).
Proof. unfold after;cbn [rename_formula];rewrite law_rename,ren_shift,rename_shift;reflexivity. Qed.
Lemma after_subst P x f:subst_formula f (after P x)=after (sub f P) (subst_term f x).
Proof. unfold after;cbn [subst_formula];rewrite law_subst,lifted,ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma closure_rename P f:rename_formula f (closure P)=closure (ren f P).
Proof. unfold closure;cbn [rename_formula];rewrite after_rename,ren_shift;reflexivity. Qed.
Definition use_law G P u v (H:derives G (closure P)) (T:derives G (accepted P u v)) (C:derives G (check (test_at P) u)):derives G (check (test_at P) v).
Proof. pose proof (all_elim G _ u H) as A;unfold inst in A;rewrite after_subst,one in A.
 pose proof (all_elim G _ v A) as B;unfold inst in B;rewrite law_subst,one,instantiate_shift_term in B;exact (imp_elim _ _ _ (imp_elim _ _ _ B T) C). Defined.
Definition rows P:=ArithmeticNormalHistorySyntax.rows (carrier P) (table P) (depth P) (digits P) (length P).
Lemma rows_rename P f:rename_formula f (rows P)=rows (ren f P).
Proof. apply ArithmeticNormalHistorySyntax.rows_rename. Qed.
Lemma digit_rename P i u f:rename_formula f (digit P i u)=digit (ren f P) (rename_term f i) (rename_term f u).
Proof. apply bounded_digit_rename. Qed.
Definition value_at_zero G P u (E:derives G (digit P Zero (endpoint P))) (D:derives G (digit P Zero u)) (C:derives G (check (test_at P) u)):derives G (check (test_at P) (endpoint P)).
Proof. eapply change;[exact (ArithmeticNormalHistoryTraversal.digit_unique G (digits P) (Succ (carrier P)) Zero u (endpoint P) D E)|exact C]. Defined.
Definition zero G P (E:derives G (digit P Zero (endpoint P))):derives G (at_index P Zero).
Proof. pose proof (renaming _ _ S E) as e;rewrite digit_rename in e.
 apply all_intro,imp_intro,imp_intro,imp_intro,imp_intro;eapply (value_at_zero _ (ren S P) (Var 0));[do 4 apply under;exact e|apply under,here|apply here]. Defined.
Definition open_previous G P i u Z (J:derives G (Le (Succ i) (length P))) (R:derives G (rows P)) (D:derives G (digit P (Succ i) u))
 (go:forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall v,
 derives K (digit (ren f P) (rename_term f i) v)->derives K (accepted (ren f P) (rename_term f u) v)->derives K (rename_formula f Z)):derives G Z.
Proof.
 pose proof (ArithmeticNormalHistoryRows.use_rows G (carrier P) (table P) (depth P) (digits P) (length P) i R J) as rr.
 pose proof (ArithmeticNormalHistoryTraversal.from_row G (carrier P) (table P) (depth P) (digits P) (Succ i) i u (eq_reflexivity G (Succ i)) D rr) as X.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 (carrier P));[|exact X];unfold ArithmeticQuantifierBlocks.raise.
 eapply (go _ (fun j=>1+j) (ArithmeticFusedZeroFrameWitnesses.raised 1 (carrier P) G _) (Var 0));[eapply and_left;apply here|eapply and_right;apply here].
Defined.
Definition next_value G P i u (H:derives G (at_index P i)) (T:derives G (closure P)) (R:derives G (rows P))
 (J:derives G (Le (Succ i) (length P))) (D:derives G (digit P (Succ i) u)) (C:derives G (check (test_at P) u)):derives G (check (test_at P) (endpoint P)).
Proof.
 eapply (open_previous G P i u);[exact J|exact R|exact D|];intros K f m v d a;rewrite check_rename.
 pose proof (m _ H) as h;rewrite at_rename in h;pose proof (m _ T) as t;rewrite closure_rename in t.
 pose proof (m _ J) as j;cbn [rename_formula rename_term] in j;pose proof (m _ C) as c;rewrite check_rename in c.
 eapply (use_at K (ren f P) (rename_term f i) v);[exact h|apply ArithmeticCallBounds.forget_successor;exact j|exact d|eapply use_law;[exact t|exact a|exact c]].
Defined.
Definition next G P i (H:derives G (at_index P i)) (T:derives G (closure P)) (R:derives G (rows P)):derives G (at_index P (Succ i)).
Proof.
 pose proof (renaming _ _ S H) as h;rewrite at_rename in h;pose proof (renaming _ _ S T) as t;rewrite closure_rename in t;pose proof (renaming _ _ S R) as r;rewrite rows_rename in r.
 apply all_intro,imp_intro,imp_intro,imp_intro,imp_intro;eapply (next_value _ (ren S P) (shift_term i) (Var 0));[do 4 apply under;exact h|do 4 apply under;exact t|do 4 apply under;exact r|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition all_suffixes G P (T:derives G (closure P)) (R:derives G (rows P)) (E:derives G (digit P Zero (endpoint P))):derives G (All (property P)).
Proof.
 apply induct;[apply at_bounded|rewrite property_inst;apply zero;exact E|].
 pose proof (renaming _ _ S T) as t;rewrite closure_rename in t;pose proof (renaming _ _ S R) as r;rewrite rows_rename in r.
 rewrite property_next;apply all_intro,imp_intro,next;[apply here|apply under;exact t|apply under;exact r].
Defined.
Theorem suffix G P i u (T:derives G (closure P)) (R:derives G (rows P)) (E:derives G (digit P Zero (endpoint P)))
 (I:derives G (Le i (length P))) (D:derives G (digit P i u)) (C:derives G (check (test_at P) u)):derives G (check (test_at P) (endpoint P)).
Proof. pose proof (all_elim G _ i (all_suffixes G P T R E)) as h;rewrite property_inst in h;exact (use_at G P i u h I D C). Qed.
End ArithmeticParallelHistoryInvariant.
Print Assumptions ArithmeticParallelHistoryInvariant.suffix.
