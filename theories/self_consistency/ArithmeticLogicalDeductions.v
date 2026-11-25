(** Small proof-data combinators in the independent EA calculus. These
    assemble derives constructors and never appeal to standard-model truth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic.
Module ArithmeticLogicalDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
  ElementaryArithmetic.ElementaryArithmetic.
Definition here G A : derives (A::G) A:=assumption (A::G) A (or_introl eq_refl).
Definition under G A B (d:derives G B) : derives (A::G) B:=
  weaken G (A::G) B (fun C H=>or_intror H) d.
Definition forward G A B (e:derives G (Iff A B)) (d:derives G A) : derives G B:=
  imp_elim _ _ _ (and_left _ _ _ e) d.
Definition backward G A B (e:derives G (Iff A B)) (d:derives G B) : derives G A:=
  imp_elim _ _ _ (and_right _ _ _ e) d.
Definition equivalence_refl G A : derives G (Iff A A):=and_intro _ _ _ (identity G A) (identity G A).
Definition equivalence_imp G A A' B B' (a:derives G (Iff A A')) (b:derives G (Iff B B')) :
  derives G (Iff (Imp A B) (Imp A' B')).
Proof.
  apply and_intro;apply imp_intro;apply imp_intro.
  - eapply forward;[exact (under _ _ _ (under _ _ _ b))|].
    eapply imp_elim;[exact (under _ _ _ (here G (Imp A B)))|].
    eapply backward;[exact (under _ _ _ (under _ _ _ a))|apply here].
  - eapply backward;[exact (under _ _ _ (under _ _ _ b))|].
    eapply imp_elim;[exact (under _ _ _ (here G (Imp A' B')))|].
    eapply forward;[exact (under _ _ _ (under _ _ _ a))|apply here].
Defined.
Definition equivalence_and G A A' B B' (a:derives G (Iff A A')) (b:derives G (Iff B B')) :
  derives G (Iff (And A B) (And A' B')).
Proof.
  apply and_intro;apply imp_intro;apply and_intro.
  - eapply forward;[exact (under _ _ _ a)|eapply and_left;apply here].
  - eapply forward;[exact (under _ _ _ b)|eapply and_right;apply here].
  - eapply backward;[exact (under _ _ _ a)|eapply and_left;apply here].
  - eapply backward;[exact (under _ _ _ b)|eapply and_right;apply here].
Defined.
Definition equivalence_or G A A' B B' (a:derives G (Iff A A')) (b:derives G (Iff B B')) :
  derives G (Iff (Or A B) (Or A' B')).
Proof.
  apply and_intro;apply imp_intro;eapply or_elim;[apply here| | |apply here| |].
  - apply or_left;eapply forward;[exact (under _ _ _ (under _ _ _ a))|apply here].
  - apply or_right;eapply forward;[exact (under _ _ _ (under _ _ _ b))|apply here].
  - apply or_left;eapply backward;[exact (under _ _ _ (under _ _ _ a))|apply here].
  - apply or_right;eapply backward;[exact (under _ _ _ (under _ _ _ b))|apply here].
Defined.
End ArithmeticLogicalDeductions.
Print Assumptions ArithmeticLogicalDeductions.equivalence_imp.
Print Assumptions ArithmeticLogicalDeductions.equivalence_and.
Print Assumptions ArithmeticLogicalDeductions.equivalence_or.
