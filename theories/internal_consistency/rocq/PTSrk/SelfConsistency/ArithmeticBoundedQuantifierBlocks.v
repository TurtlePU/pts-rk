(** Actual logical deductions for blocks of bounded local clause variables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticQuantifierBlocks.
Module ArithmeticBoundedQuantifierBlocks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Fixpoint alls n V A := match n with
| 0=>A | S n=>BAll V (alls n (shift_term V) A) end.
Fixpoint exists_block n V A := match n with
| 0=>A | S n=>BEx V (exists_block n (shift_term V) A) end.
Fixpoint context n V G := match n with
| 0=>G | S n=>context n (shift_term V) (Le (Var 0) (shift_term V)::map shift_formula G) end.
Lemma context_inclusion n : forall V G H,incl G H->incl (context n V G) (context n V H).
Proof.
  induction n;intros V G H E;cbn [context];[exact E|apply IHn].
  intros A [<-|HA];[left;reflexivity|right].
  apply in_map_iff in HA as [B [<- HB]];apply in_map,E,HB.
Qed.
Lemma alls_bounded n : forall V A,bounded A->bounded (alls n V A).
Proof. induction n;intros;cbn [alls];[assumption|apply bounded_all,IHn;assumption]. Qed.
Lemma exists_bounded n : forall V A,bounded A->bounded (exists_block n V A).
Proof. induction n;intros;cbn [exists_block];[assumption|apply bounded_ex,IHn;assumption]. Qed.
Definition introduce n : forall V G A,derives (context n V G) A->derives G (alls n V A).
Proof.
  induction n;intros V G A H;cbn [alls context] in *;[exact H|].
  apply all_intro,imp_intro,IHn;exact H.
Defined.
Definition fresh n : forall V G A,derives G (alls n V A)->derives (context n V G) A.
Proof.
  induction n;intros V G A H;cbn [alls context] in *;[exact H|].
  apply IHn;eapply imp_elim;[apply under;exact (fresh_all G _ H)|apply here].
Defined.
Definition push n : forall V G A,derives G A->derives (context n V G) (raise n A).
Proof.
  induction n;intros V G A H;cbn [context].
  - rewrite raise_zero;exact H.
  - rewrite <-raise_next;apply IHn,under;exact (renaming _ _ S H).
Defined.
Definition eliminate n : forall V G A B,
  derives (A::context n V G) (raise n B)->derives G (exists_block n V A)->derives G B.
Proof.
  induction n;intros V G A B H K.
  - cbn [context exists_block] in *;rewrite raise_zero in H.
    exact (imp_elim _ _ _ (imp_intro _ _ _ H) K).
  - eapply ex_elim;[exact K|].
    eapply imp_elim with (A:=Le (Var 0) (shift_term V));[apply imp_intro|eapply and_left;apply here].
    eapply IHn;[|eapply and_right;apply under,here].
    rewrite raise_next;apply (weaken (A::context (S n) V G));[|exact H].
    intros X HX;cbn [context] in *;destruct HX as [<-|HX];[left;reflexivity|right].
    eapply context_inclusion;[|exact HX].
    intros Y [<-|HY];[left;reflexivity|right;right;exact HY].
Defined.
End ArithmeticBoundedQuantifierBlocks.
Print Assumptions ArithmeticBoundedQuantifierBlocks.fresh.
Print Assumptions ArithmeticBoundedQuantifierBlocks.eliminate.
