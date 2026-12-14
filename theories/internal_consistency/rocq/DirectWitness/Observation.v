(** Executable ground observation of the published two-input matrix.
    The equivalence is for each pair separately, before the trace bound
    is existentially quantified. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia Logic.ConstructiveEpsilon.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ExplicitJudgments
  ArithmeticCheckerArithmetization ExplicitBinaryProofs ArithmeticCheckerProgram
  ArithmeticProgramTrace ArithmeticClauseFormula ArithmeticTraceDeductions ArithmeticTraceSyntax.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax.
Module Published := ArithmeticCheckerArithmetization.ArithmeticCheckerArithmetization.
Module Source := ExplicitJudgments.ExplicitJudgments.
Module Check := ExplicitBinaryProofs.ExplicitBinaryProofs.

Definition atom_value (v : nat -> nat) a := match a with
 | PEq x y => Nat.eqb (v x) (v y) | PLe x y => Nat.leb (v x) (v y)
 | PZero x => Nat.eqb (v x) 0 | PSucc x y => Nat.eqb (S (v x)) (v y)
 | PAdd x y z => Nat.eqb (v x + v y) (v z)
 | PMul x y z => Nat.eqb (v x * v y) (v z)
 | PExp x y => Nat.eqb (2 ^ v x) (v y)
 end.

Fixpoint scan f (b : nat) : bool :=
 match b with 0 => f 0 | S k => andb (scan f k) (f (S k)) end.
Lemma scan_true f b : scan f b = true <-> forall x, x <= b -> f x = true.
Proof.
 induction b as [|k IH]; cbn.
 - split; [intros H x L; replace x with 0 by lia; exact H|auto].
 - rewrite andb_true_iff, IH. split.
   + intros [H T] x L. destruct (Nat.eq_dec x (S k)); [congruence|apply H; lia].
   + intros H; split; intros; apply H; lia.
Qed.
Lemma scan_some f b :
 negb (scan (fun x => negb (f x)) b) = true <-> exists x, x <= b /\ f x = true.
Proof.
 induction b as [|k IH]; cbn.
 - rewrite negb_involutive; split; [intro H; exists 0; auto|].
   intros [x [L H]]; replace x with 0 in H by lia; exact H.
 - rewrite negb_andb, negb_involutive,orb_true_iff,IH. split.
   + intros [[x [L H]]|H]; [exists x|exists (S k)]; split; auto; lia.
   + intros [x [L H]]. destruct (Nat.eq_dec x (S k)); [right; congruence|left; exists x; auto with arith; split; auto; lia].
Qed.
Fixpoint eval F (v : nat -> nat) := match F with
 | Atom a => atom_value v a | PBot => false
 | PAnd a b => eval a v && eval b v | POr a b => eval a v || eval b v
 | PImp a b => negb (eval a v) || eval b v
 | PAll i a => scan (fun x => eval a (extend x v)) (v i)
 | PEx i a => negb (scan (fun x => negb (eval a (extend x v))) (v i))
 end.
Lemma exact_eval F : forall v, eval F v = true <-> holds v (embed F).
Proof.
 induction F; intros v; cbn [eval embed holds].
 - destruct p; cbn [atom_value embed_atom holds term_value]; first [apply Nat.eqb_eq|apply Nat.leb_le].
 - intuition discriminate.
 - rewrite orb_true_iff,negb_true_iff; specialize (IHF1 v); specialize (IHF2 v).
   destruct (eval F1 v), (eval F2 v); intuition congruence.
 - rewrite andb_true_iff, IHF1, IHF2; reflexivity.
 - rewrite orb_true_iff, IHF1, IHF2; reflexivity.
 - rewrite scan_true; split; intros H x L; apply IHF, H, L.
 - rewrite scan_some; split; intros [x [L H]]; exists x; split; auto; apply IHF; exact H.
Qed.
Definition environment p w := extend w (extend p (fun _ => 0)).
Definition accepts F p w := eval F (environment p w).
Definition identity :=
  Source.typ_lambda ε (𝓤 0) (𝓤 0) (var fzero) 0 0
    (Source.typ_sort ε 0 Source.wf_empty)
    (Source.typ_sort _ 0 (Source.wf_extend ε _ 0 (Source.typ_sort ε 0 Source.wf_empty)))
    (Source.typ_variable _ fzero (Source.wf_extend ε _ 0 (Source.typ_sort ε 0 Source.wf_empty))).
Definition identity_code := Check.quote identity.
Lemma identity_positive : exists w, accepts Published.ProofTrace identity_code w = true.
Proof.
 destruct (proj2 (Published.proof_trace_exact (extend identity_code (fun _ => 0)))
   (Check.quoted_proof_checked _ _ _ _ identity)) as [w H].
 exists w; apply exact_eval; exact H.
Qed.
Definition identity_trace : {w | accepts Published.ProofTrace identity_code w = true}.
Proof.
 apply constructive_indefinite_ground_description_nat;
 [intro w; apply Bool.bool_dec|exact identity_positive].
Defined.
Theorem malformed w : accepts Published.ProofTrace 0 w = false.
Proof.
 destruct (accepts _ _ _) eqn:E; [|reflexivity].
 apply exact_eval in E.
 assert (H : Check.proof_check 0 = true).
 { apply (Published.proof_trace_exact (extend 0 (fun _ => 0))); exists w; exact E. }
 discriminate H.
Qed.

Module Rows := ArithmeticProgramTrace.ArithmeticProgramTrace.
Module Raw := ArithmeticTraceSyntax.ArithmeticTraceSyntax.
Module Steps := ArithmeticTraceDeductions.ArithmeticTraceDeductions.
Module Clause := ArithmeticClauseFormula.ArithmeticClauseFormula.
Lemma empty_table_bound P x v :
 ~ holds (extend 0 v) (embed (Rows.predicate_trace P x)).
Proof.
 intro HT. destruct HT as [t [_ [b [_ [n [L [_ H]]]]]]].
 apply Steps.flatten_standard_sound in H.
 apply Clause.earlier_exact in H. destruct H as [j [H _]].
 change (j < n) in H. change (n <= 0) in L. lia.
Qed.
Theorem mismatched : accepts Published.ProofTrace identity_code 0 = false.
Proof.
 destruct (accepts _ _ _) eqn:E; [|reflexivity]. exfalso.
 apply exact_eval in E. unfold Published.ProofTrace, environment in E. exact (empty_table_bound _ _ _ E).
Qed.
Print Assumptions exact_eval.
Print Assumptions identity_trace.
Print Assumptions malformed.
Print Assumptions mismatched.
