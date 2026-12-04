(** Specialization and refutation for *any* genuine guard. No source
    deduction of the conclusion appears in these interfaces. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From Robinson Require Import FiniteFold.
From Robinson Require ModelDiagram.
From FiniteReflection Require Reading Inference Diagram.
Import FirstOrder FunctionalSyntax ListNotations.

Lemma specialize_diagram g p G top c b :
 @derives 0 G (Reading.close g p) ->
 derives G (implication (Reading.test top c b zero g) (Reading.read top c b zero p)).
Proof.
 intro proof. pose proof (universal_elim _ _ _ top proof) as step1.
 unfold instantiate in step1; cbn [Reading.close fsubst] in step1.
 rewrite Reading.test_sub, Reading.read_sub in step1.
 pose proof (universal_elim _ _ _ c step1) as step2.
 unfold instantiate in step2; cbn [fsubst] in step2.
 rewrite Reading.test_sub, Reading.read_sub in step2.
 pose proof (universal_elim _ _ _ b step2) as step3.
 unfold instantiate in step3; cbn [fsubst] in step3.
 rewrite Reading.test_sub, Reading.read_sub in step3.
 change (derives G (implication
 (Reading.test (tsubst (fin_match b variable) (tsubst (lift_sub (fin_match c variable))
 (trename fsucc (trename fsucc top)))) (tsubst (fin_match b variable) (trename fsucc c)) b zero g)
 (Reading.read (tsubst (fin_match b variable) (tsubst (lift_sub (fin_match c variable))
 (trename fsucc (trename fsucc top)))) (tsubst (fin_match b variable) (trename fsucc c)) b zero p))) in step3.
 rewrite !ModelDiagram.lift_term,!instance_shift_term in step3. exact step3.
Qed.

Definition size k g p := Nat.max (Diagram.budget k 0 g) (Diagram.T.room k 0 p).
Definition instance_at k g p := Diagram.row_read k (size k g p) p 0 zero.

Theorem instantiate k g p (auth : Inference.genuine g) :
  @derives 0 [] (implication (Reading.close g p) (instance_at k g p)).
Proof.
 apply implication_intro.
 pose proof (@specialize_diagram g p _ (numeral (Diagram.D.top k))
    (numeral (Diagram.D.period (size k g p))) (Diagram.atom_table k (size k g p))
    (here_rule [] (Reading.close g p))) as use.
 eapply implication_elim; [exact use|].
 exact (Diagram.admission k (size k g p) g auth 0 0 0 _ (Nat.le_max_l _ _) ltac:(cbn;lia)).
Qed.

Theorem refute k g p (auth : Inference.genuine g) (bad : ~ Diagram.T.den k 0 p) :
  @derives 0 [] (neg (Reading.close g p)).
Proof.
 apply implication_intro.
 pose proof (under [] _ (Reading.close g p) (instantiate k g p auth)) as use.
 pose proof (proj2 (Diagram.report k (size k g p) p 0 0 0 [Reading.close g p]
     (Nat.le_max_r _ _) ltac:(cbn;lia)) bad) as contra.
 eapply implication_elim; [exact contra|].
 exact (implication_elim _ _ _ _ use (here_rule [] (Reading.close g p))).
Qed.

(** A false conclusion and an actually satisfiable antecedent, without any
    inconsistent hypothesis or appeal to the PTS consistency theorem. *)
Example false_instance :
  let a := Reading.H.Eq (Reading.H.Var 0) (Reading.H.Var 0) in
  @derives 0 [] (neg (Reading.close (Reading.leaf a) (Reading.H.Not a))).
Proof.
 cbn zeta. apply (refute 0).
 - exists (Theories.LEqRefl (Reading.H.Var 0)); reflexivity.
 - intro h. apply h. reflexivity.
Qed.
Print Assumptions instantiate.
Print Assumptions refute.
Print Assumptions false_instance.
