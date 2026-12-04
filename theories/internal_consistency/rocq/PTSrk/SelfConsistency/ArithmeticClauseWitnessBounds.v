(** Extract bounded clause-local witnesses from the ORIGINAL flattened trace,
    retaining each literal functional clause body. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticTraceSyntax
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedTraceElimination.
Module ArithmeticClauseWitnessBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticTraceSyntax.ArithmeticTraceSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedTraceElimination.ArithmeticBoundedTraceElimination.
Lemma exists_outer k : forall A,exists_n (S k) A=TEx (exists_n k A).
Proof. induction k;intro A;cbn [exists_n];[reflexivity|apply IHk]. Qed.
Lemma bounded_prefix k : forall w rho A,bounded_functional w rho (exists_n k A)=
  exists_block k (Var w) (bounded_functional (k+w) (lift_many k rho) A).
Proof.
  induction k;intros;[reflexivity|].
  rewrite exists_outer;cbn [bounded_functional exists_block shift_term rename_term].
  rewrite IHk,lift_many_next,Nat.add_succ_r;reflexivity.
Qed.
Definition map_exists k : forall V A B,derives [] (Imp A B)->forall G,
  derives G (exists_block k V A)->derives G (exists_block k V B).
Proof.
  induction k;intros V A B D G H;cbn [exists_block] in *.
  - exact (imp_elim _ _ _ (closed G _ D) H).
  - eapply ex_elim;[exact H|].
    apply fresh_exists,and_intro;[eapply and_left;apply here|].
    eapply IHk;[exact D|eapply and_right;apply here].
Defined.
Definition prefix_eliminate k G w rho A (H:derives G (bounded_functional w rho (exists_n k A))) :
  derives G (exists_block k (Var w) (rename_formula (lift_many k rho) (functional A))).
Proof.
  rewrite bounded_prefix in H;eapply map_exists;[|exact H].
  apply imp_intro;apply ArithmeticBoundedTraceElimination.forget with (w:=k+w);apply here.
Defined.
Definition clause_certificate w rho c T b i := exists_block (local_count c) (Var w)
  (rename_formula (lift_many (local_count c) rho)
    (functional (clause_body c (up (local_count c) T) (up (local_count c) b) (up (local_count c) i)))).
Definition clause_eliminate G w rho c T b i
  (H:derives G (bounded_functional w rho (clause_formula c T b i))) :
  derives G (clause_certificate w rho c T b i).
Proof. apply prefix_eliminate;exact H. Defined.
Fixpoint program_certificate P w rho T b i := match P with
| []=>Bot
| c::P=>Or (clause_certificate w rho c T b i) (program_certificate P w rho T b i) end.
Definition program_eliminate P : forall G w rho T b i,
  derives G (bounded_functional w rho (program_formula P T b i))->
  derives G (program_certificate P w rho T b i).
Proof.
  induction P;intros G w rho T b i H;cbn [program_certificate];[exact H|].
  cbn [program_formula bounded_functional] in H.
  eapply or_elim;[exact H|apply or_left,clause_eliminate,here|apply or_right,IHP,here].
Defined.
End ArithmeticClauseWitnessBounds.
Print Assumptions ArithmeticClauseWitnessBounds.prefix_eliminate.
Print Assumptions ArithmeticClauseWitnessBounds.program_eliminate.
