(** At stage j take all actual observations available at any prefix up to j.
    A stage ceiling is an EA term in the prefix and the supplied parameters.
    All four numerical witnesses sit below that ceiling. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticAdditionCancellation ArithmeticBoundedBlockSubstitution.
From ManuscriptArithmeticTerminal Require FreshTest.
From ManuscriptArithmeticTransport Require Import ObservationGrid BoundedObservation ObservationReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation sh:=shift_term.
Definition evaluate L (p:nat->term) j:=st (ArithmeticBoundedBlockSubstitution.cons j p) L.
Lemma eval_ren L p j f:rn f(evaluate L p j)=evaluate L (map_terms(rn f)p)(rn f j).
Proof. unfold evaluate;induction L;cbn [rn st];try congruence;destruct n;reflexivity. Qed.
Lemma eval_sub L p j f:st f(evaluate L p j)=evaluate L (map_terms(st f)p)(st f j).
Proof. unfold evaluate;induction L;cbn [st];try congruence;destruct n;reflexivity. Qed.
Lemma eval_ext L p q j (S:forall i,p i=q i):evaluate L p j=evaluate L q j.
Proof. unfold evaluate;apply subst_term_ext;intros [|i];[reflexivity|apply S]. Qed.
Definition width L (p:nat->term) j:=Add (p 0)(evaluate L p j).
Lemma width_ren L p j f:rn f(width L p j)=width L (map_terms(rn f)p)(rn f j).
Proof. unfold width;cbn [rn];rewrite eval_ren;reflexivity. Qed.
Lemma width_sub L p j f:st f(width L p j)=width L (map_terms(st f)p)(st f j).
Proof. unfold width;cbn [st];rewrite eval_sub;reflexivity. Qed.
Lemma width_ext L p q j (S:forall i,p i=q i):width L p j=width L q j.
Proof. unfold width;rewrite (S 0),(eval_ext L p q j S);reflexivity. Qed.
Definition seen L p j t:=BEx j(within (width L (map_terms sh p) (Var 0)) (sh t)).
Lemma seen_ren L p j t f:rename_formula f(seen L p j t)=seen L (map_terms(rn f)p)(rn f j)(rn f t).
Proof. unfold seen,BEx;cbn [rename_formula];rewrite within_ren,width_ren,!ArithmeticFormulaActions.rename_shift.
 rewrite (width_ext L _ (map_terms sh (map_terms(rn f)p))) by (intro i;apply ArithmeticFormulaActions.rename_shift);reflexivity. Qed.
Lemma seen_sub L p j t f:subst_formula f(seen L p j t)=seen L (map_terms(st f)p)(st f j)(st f t).
Proof. unfold seen,BEx;cbn [subst_formula];rewrite within_sub,width_sub,!ArithmeticDigitSubstitution.lift_shift.
 rewrite (width_ext L _ (map_terms sh (map_terms(st f)p))) by (intro i;apply ArithmeticDigitSubstitution.lift_shift);reflexivity. Qed.
Lemma seen_ext L p q j t (S:forall i,p i=q i):seen L p j t=seen L q j t.
Proof. unfold seen;rewrite (width_ext L (map_terms sh p) (map_terms sh q)) by (intro i;unfold map_terms;rewrite S;reflexivity);reflexivity. Qed.
Definition observations L:=Predicate (seen L) (seen_ren L) (seen_sub L)
 (fun p j t=>bounded_ex _ _ (BoundedObservation.small _ _)) (seen_ext L).
Lemma record G L p j t k (B:derives G(Le k j)) (D:derives G(within (width L p k) t)):derives G(seen L p j t).
Proof.
 apply (ex_intro _ _ k);unfold inst;cbn [subst_formula];rewrite within_sub,width_sub,!instantiate_shift_term.
 rewrite (width_ext L _ p) by (intro i;apply instantiate_shift_term);exact (and_intro _ _ _ B D).
Qed.
Lemma use_seen G L p j t Z (D:derives G(seen L p j t))
 (use:forall J f k, (forall A,derives G A->derives J(rename_formula f A)) ->
 derives J(Le k (rn f j)) -> derives J(within (width L (map_terms(rn f)p) k)(rn f t)) -> derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply ex_elim;[exact D|]. apply (use _ S (Var 0));[intros A P;apply under,renaming,P|eapply and_left;apply here|eapply and_right;apply here].
Qed.
Lemma grow G L p j k t (B:derives G(Le j k)) (P:derives G(seen L p j t)):derives G(seen L p k t).
Proof.
 eapply use_seen;[exact P|]. intros J f h mv low D;rewrite seen_ren.
 eapply record;[eapply transitive;[exact low|exact(mv _ B)]|exact D].
Qed.
Lemma start G L p V h (base:derives G(Le (ceiling V) (p 0))) (B:derives G(Le (FreshTest.sort_input h) V)):
 derives G(seen L p Zero (FreshTest.sort_input h)).
Proof.
 eapply (record _ _ _ _ _ Zero);[apply reflexive|].
 eapply BoundedObservation.weaken;[eapply transitive;[exact base|apply ArithmeticAdditionCancellation.extend_right]|].
 exact (ObservationReserve.window _ _ _ B).
Qed.
Lemma reject G L p j:derives G(Not(seen L p j FreshTest.var0)).
Proof.
 apply imp_intro;eapply use_seen;[apply here|]. intros J f k mv low D;apply (imp_elim _ _ _ (BoundedObservation.rejects _ _) D).
Qed.
Print Assumptions start.
Print Assumptions reject.
