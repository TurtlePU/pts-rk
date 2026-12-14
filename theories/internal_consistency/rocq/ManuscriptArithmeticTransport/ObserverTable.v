(** Construct all endpoint and monotonicity laws of the terminal finite test
    directly from actual bounded observations. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticQuantifierBlocks ArithmeticFiniteSetActions
 ArithmeticBoundedBlockMapping ArithmeticBoundedBlockSubstitution.
From ManuscriptArithmeticTerminal Require FreshTest Observability.
From ManuscriptArithmeticTransport Require Import ObservationGrid ObservationStages.
From ManuscriptArithmeticTransport Require TraceActions ObservationReserve MarkerStates.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation state:=TraceActions.state.
Local Abbreviation growth:=TraceActions.monotonic.
Local Abbreviation seeds:=MarkerStates.seeds.
Local Abbreviation fresh:=FreshTest.var0.
Local Abbreviation rep L:= (represents (observations L)).
Fixpoint context n (G:list formula):=match n with 0=>G|S k=>context k (map shift_formula G) end.
Lemma push n:forall G A,derives G A->derives (context n G)(ArithmeticQuantifierBlocks.raise n A).
Proof. induction n;intros;[rewrite ArithmeticQuantifierBlocks.raise_zero;assumption|].
 rewrite <-ArithmeticQuantifierBlocks.raise_next;apply IHn,renaming;assumption. Qed.
Lemma close_all n:forall G A,derives (context n G) A->derives G(ArithmeticQuantifierBlocks.alls n A).
Proof. induction n;intros;[assumption|apply all_intro,IHn;assumption]. Qed.
Lemma advance G L p V M F j k t (P:derives G(rep L p V M F)) (B:derives G(Le j k)) (R:derives G(Le k M))
 (D:derives G(state F j t)):derives G(state F k t).
Proof.
 pose proof (ObservationGrid.read _ _ _ _ _ _ _ _ P D) as row.
 eapply (ObservationGrid.write _ _ _ _ _ _ _ _ P);[exact R|exact (and_left _ _ _ (and_right _ _ _ row))|].
 eapply ObservationStages.grow;[exact B|exact (and_right _ _ _ (and_right _ _ _ row))].
Qed.
Lemma monotone G L p V M F (P:derives G(rep L p V M F)):derives G(growth F M).
Proof.
 pose proof (push 3 _ _ P) as R;unfold ArithmeticQuantifierBlocks.raise in R;rewrite represents_ren in R.
 apply close_all;do 3 apply imp_intro;eapply advance;[do 3 apply under;exact R|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Lemma initialized G L p V M F (P:derives G(rep L p V M F)) (base:derives G(Le (ObservationReserve.ceiling V)(p 0))):
 derives G(seeds V F).
Proof.
 pose proof (renaming _ _ S P) as R;rewrite represents_ren in R.
 pose proof (renaming _ _ S base) as b;cbn [rename_formula] in b;rewrite ObservationReserve.ceiling_ren in b.
 apply all_intro,imp_intro;eapply ObservationGrid.write;[apply under;exact R|apply zero|apply here|].
 eapply ObservationStages.start;[apply under;exact b|apply here].
Qed.
Lemma negative G L p V M F (P:derives G(rep L p V M F)):derives G(Not(state F M fresh)).
Proof.
 apply imp_intro.
 pose proof (ObservationGrid.read _ _ _ _ _ _ M fresh (under _ (state F M fresh) _ P) (here G (state F M fresh))) as cell.
 exact (imp_elim _ _ _ (ObservationStages.reject _ L p M) (and_right _ _ _ (and_right _ _ _ cell))).
Qed.
Definition laws L p V M F:=And (rep L p V M F)(And (growth F M)(And (seeds V F)(Not(state F M fresh)))).
Definition allocated L p V M:=BEx (ArithmeticFiniteSetActions.capacity(length V M))
 (laws L (map_terms sh p)(sh V)(sh M)(Var 0)).
Lemma allocate G L p V M (base:derives G(Le (ObservationReserve.ceiling V)(p 0))):derives G(allocated L p V M).
Proof.
 eapply (ArithmeticBoundedBlockMapping.map_block 1);[|exact (ObservationGrid.build G (observations L) p V M)].
 pose proof (renaming _ _ S base) as b;cbn [rename_formula] in b;rewrite ObservationReserve.ceiling_ren in b.
 apply and_intro;[apply here|]. apply and_intro;[eapply monotone;apply here|].
 apply and_intro;[eapply initialized;[apply here|do 2 apply under;exact b]|eapply negative;apply here].
Qed.
Definition parameters V p:=ArithmeticBoundedBlockSubstitution.cons (ObservationReserve.ceiling V) p.
Theorem build G L V M p:derives G(allocated L (parameters V p) V M).
Proof. apply allocate,reflexive. Qed.
Print Assumptions build.
