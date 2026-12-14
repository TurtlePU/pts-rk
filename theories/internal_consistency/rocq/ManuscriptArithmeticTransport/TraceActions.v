(** A bounded observation predicate indexed by spent work. A physical
    certificate acts in both directions and advances the index by its
    own charge. Predicates can be supplied as finite arithmetic bit tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions ArithmeticBoundedDigits ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticAdditionOrder ArithmeticAdditionAssociativity ArithmeticAdditionCancellation ArithmeticDigitBounds.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptArithmeticTransport Require PhysicalBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition state F j t:=ArithmeticFiniteComprehension.member F (pair_term j t).
Lemma state_ren F j t f : rename_formula f (state F j t)=state (rn f F) (rn f j) (rn f t).
Proof. unfold state;rewrite ArithmeticFiniteSetActions.member_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma state_sub F j t f : subst_formula f (state F j t)=state (st f F) (st f j) (st f t).
Proof. unfold state;rewrite ArithmeticFiniteSetActions.member_subst,ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Definition monotonic F M:=ArithmeticQuantifierBlocks.alls 3
 (Imp (Le (Var 2) (Var 1)) (Imp (Le (Var 1) (up 3 M))
 (Imp (state (up 3 F) (Var 2) (Var 0)) (state (up 3 F) (Var 1) (Var 0))))).
Lemma const_all k : forall A G s,derives G (subst_formula (tail k s) (ArithmeticQuantifierBlocks.alls k A)) ->
 derives G (subst_formula s A).
Proof.
 induction k;intros A G s H;[exact H|].
 pose proof (all_elim _ _ (s k) H) as P. rewrite body_inst,tail_cons in P. apply IHk;exact P.
Qed.
Lemma all_assigned k G A a (H:derives G (ArithmeticQuantifierBlocks.alls k A)):
 derives G (subst_formula (assign k a) A).
Proof. apply (const_all k);rewrite tail_formula;exact H. Qed.
Lemma mono_ren F M f:rename_formula f(monotonic F M)=monotonic (rn f F) (rn f M).
Proof. unfold monotonic;cbn [ArithmeticQuantifierBlocks.alls rename_formula];rewrite !state_ren;
 cbn [rn];unfold up;rewrite !rename_term_comp;reflexivity. Qed.
Lemma grow G F M j k t (D:derives G(monotonic F M)) (jk:derives G(Le j k)) (km:derives G(Le k M))
 (h:derives G(state F j t)):derives G(state F k t).
Proof.
 pose (v:=fun i=>nth i [t;k;j] Zero).
 pose proof (all_assigned 3 _ _ v D) as A;cbn [subst_formula] in A;rewrite !state_sub in A;
 cbn [st] in A;rewrite !assign_up in A.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ A jk) km) h).
Qed.
Definition local F M p s t j:=Imp (Le (Add j p) M)
 (And (Imp (state F j s) (state F (Add j p) t)) (Imp (state F j t) (state F (Add j p) s))).
Definition action F M p s t:=BAll M (local (sh F) (sh M) (sh p) (sh s) (sh t) (Var 0)).
Lemma local_sub F M p s t j f : subst_formula f (local F M p s t j)=
 local (st f F) (st f M) (st f p) (st f s) (st f t) (st f j).
Proof. unfold local;cbn [subst_formula];rewrite !state_sub;reflexivity. Qed.
Lemma local_ren F M p s t j f : rename_formula f (local F M p s t j)=
 local (rn f F) (rn f M) (rn f p) (rn f s) (rn f t) (rn f j).
Proof. unfold local;cbn [rename_formula];rewrite !state_ren;reflexivity. Qed.
Lemma action_ren F M p s t f : rename_formula f (action F M p s t)=
 action (rn f F) (rn f M) (rn f p) (rn f s) (rn f t).
Proof. unfold action,BAll;cbn [rename_formula];rewrite local_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma action_sub F M p s t f : subst_formula f (action F M p s t)=
 action (st f F) (st f M) (st f p) (st f s) (st f t).
Proof. unfold action,BAll;cbn [subst_formula];rewrite local_sub,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma small F M p s t: bounded (action F M p s t).
Proof. apply bounded_all,bounded_imp;[constructor|]. apply bounded_and;apply bounded_imp;apply ArithmeticBoundedDigits.digit_bounded. Qed.
Definition use_at G F M p s t j (D:derives G(action F M p s t)) (room:derives G(Le (Add j p) M)):
 derives G(And (Imp (state F j s) (state F (Add j p) t)) (Imp (state F j t) (state F (Add j p) s))).
Proof.
 pose proof (all_elim _ _ j D) as A;unfold inst in A;cbn [subst_formula] in A;rewrite local_sub in A;
 cbn [st replace_zero] in A; rewrite !instantiate_shift_term in A.
 eapply imp_elim;[eapply imp_elim;[exact A|eapply ArithmeticOrderDeductions.transitive;
 [apply ArithmeticAdditionCancellation.extend_right|exact room]]|exact room].
Qed.
Definition choose (b:bool) x y:term:=if b then y else x.
Lemma run G F M p s t j b (D:derives G(action F M p s t)) (room:derives G(Le (Add j p) M))
 (h:derives G(state F j (choose b s t))): derives G(state F (Add j p) (choose b t s)).
Proof. destruct b; eapply imp_elim;[eapply and_right;exact (use_at _ _ _ _ _ _ _ D room)|exact h|
 eapply and_left;exact (use_at _ _ _ _ _ _ _ D room)|exact h]. Qed.

Lemma introduce G F M p s t
 (move:forall J f j b, TypingViews.moves G J f ->
  derives J (Le (Add j (rn f p)) (rn f M)) ->
  derives J (state (rn f F) j (choose b (rn f s) (rn f t))) ->
  derives J (state (rn f F) (Add j (rn f p)) (choose b (rn f t) (rn f s)))):
 derives G (action F M p s t).
Proof.
 apply all_intro,imp_intro,imp_intro,and_intro;apply imp_intro.
 - apply (move _ S (Var 0) false);[intros A P;do 3 apply under;exact (renaming _ _ S P)|apply under,here|apply here].
 - apply (move _ S (Var 0) true);[intros A P;do 3 apply under;exact (renaming _ _ S P)|apply under,here|apply here].
Qed.
Lemma identity G F M p s (D:derives G(monotonic F M)):derives G(action F M p s s).
Proof.
 apply introduce;intros J f j b mv room input;destruct b;cbn [choose] in *.
 all:eapply grow;[rewrite <-mono_ren;apply mv,D|apply ArithmeticAdditionCancellation.extend_right|exact room|exact input].
Qed.
Lemma pad G F M p q s t (D:derives G(monotonic F M)) (B:derives G(Le p q))
 (A:derives G(action F M p s t)):derives G(action F M q s t).
Proof.
 apply introduce;intros J f j b mv room input.
 pose proof (ArithmeticAdditionOrder.right_monotone J _ _ j (mv _ B)) as cost.
 eapply grow;[rewrite <-mono_ren;apply mv,D|exact cost|exact room|].
 eapply run;[rewrite <-action_ren;apply mv,A|eapply ArithmeticOrderDeductions.transitive;[exact cost|exact room]|exact input].
Qed.
Lemma flip G F M p s t (A:derives G(action F M p s t)):derives G(action F M p t s).
Proof.
 apply introduce;intros J f j b mv room input.
 pose proof (mv _ A) as moved;rewrite action_ren in moved.
 destruct b;[exact (run _ _ _ _ _ _ _ false moved room input)|exact (run _ _ _ _ _ _ _ true moved room input)].
Qed.
Lemma chain G F M j e p q s t u b
 (D:derives G(monotonic F M)) (room:derives G(Le (Add j e) M))
 (cost:derives G(Le (Add (Add j p) q) (Add j e)))
 (A:derives G(action F M p (choose b s t) (choose b t s)))
 (B:derives G(action F M q (choose b t u) (choose b u t)))
 (input:derives G(state F j s)):derives G(state F (Add j e) u).
Proof.
 pose proof (ArithmeticOrderDeductions.transitive _ _ _ _ cost room) as final.
 assert (first:derives G(Le (Add j p) M)) by
  (eapply ArithmeticOrderDeductions.transitive;[apply ArithmeticAdditionCancellation.extend_right|exact final]).
 eapply grow;[exact D|exact cost|exact room|].
 destruct b;[exact (run _ _ _ _ _ _ _ true B final (run _ _ _ _ _ _ _ true A first input))|
 exact (run _ _ _ _ _ _ _ false B final (run _ _ _ _ _ _ _ false A first input))].
Qed.
Lemma compose G F M e p q s t u (D:derives G(monotonic F M))
 (mass:derives G(Le (Succ (Add p q)) e))
 (A:derives G(action F M p s t)) (B:derives G(action F M q t u)):
 derives G(action F M e s u).
Proof.
 apply introduce;intros J f j b mv room input.
 pose proof (mv _ D) as growth;rewrite mono_ren in growth.
 pose proof (mv _ A) as left;rewrite action_ren in left.
 pose proof (mv _ B) as right;rewrite action_ren in right.
 destruct (PhysicalBudget.sums J j _ _ _ (mv _ mass)) as [forward backward].
 destruct b;[eapply (chain _ _ _ _ _ _ _ (rn f u) (rn f t) (rn f s) true growth room backward right left input)|
 eapply (chain _ _ _ _ _ _ _ (rn f s) (rn f t) (rn f u) false growth room forward left right input)].
Qed.
Print Assumptions compose.
Lemma congruent G F M p p' x x' y y'
 (P:derives G(Eq p p')) (X:derives G(Eq x x')) (Y:derives G(Eq y y'))
 (A:derives G(action F M p x y)):derives G(action F M p' x' y').
Proof.
 pose proof (eq_subst G p p' (action (sh F) (sh M) (Var 0) (sh x) (sh y))) as H.
 pose proof (eq_subst G x x' (action (sh F) (sh M) (sh p') (Var 0) (sh y))) as I.
 pose proof (eq_subst G y y' (action (sh F) (sh M) (sh p') (sh x') (Var 0))) as J.
 unfold inst in H,I,J;rewrite !action_sub,!instantiate_shift_term in H,I,J.
 exact (J Y (I X (H P A))).
Qed.
