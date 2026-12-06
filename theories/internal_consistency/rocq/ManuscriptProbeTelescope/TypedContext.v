(** Every accepted six-rule certificate carries the well-formed telescope
    of its conclusion in the same table, including at a lambda body. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticFusedSymbolicVectorClock.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeTelescope Require TypingInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation wf:=VariablePremises.wf.
Definition invariant:=wf (Var 7)(Var 8)(Var 1)(Var 2)(Var 3).
Lemma value p x:ArithmeticFusedSymbolicVectorClock.value 7 invariant p x=wf (p 0)(p 1)(x 1)(x 2)(x 3).
Proof. unfold invariant,wf,ArithmeticFusedSymbolicVectorClock.value;rewrite fact_subst;reflexivity. Qed.
Lemma cases:TypingInduction.handles invariant (Eq Zero Zero).
Proof.
 intros G p a x k member M _ _ _ F child original I;destruct k;cbn in member;try solve [exfalso;intuition discriminate].
 all:rewrite value;eapply (ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2]);
 [exact (F 0,(F 1,(F 2,tt)))|].
 1-3:exact(child 0 _ _ eq_refl).
 - eapply (VariablePremises.drop_wf _ _ _ _ _ _ _ _ (a 5) (a 9));[exact M|].
   pose proof(I 0 _ eq_refl)as P;rewrite value in P;exact P.
 - pose proof(I 0 _ eq_refl)as P;rewrite value in P;exact P.
 - pose proof(I 0 _ eq_refl)as P;rewrite value in P;exact P.
Qed.
Theorem from_typing G V R W H n D E c t T g (M:derives G(TypingProgram.model V R (Succ W) H))
 (J:derives G(typed V H n D E c t T g)):derives G(wf V H n D E).
Proof.
 pose(p:=fun j=>nth j [V;H;R;W] Zero). pose(x:=fun j=>nth j [c;n;D;E;t;T;g] Zero).
 pose proof(TypingInduction.over_typing invariant (Eq Zero Zero) (fact_bounded _ _ _ _) cases G p x M (eq_reflexivity _ _) J)as F.
 rewrite value in F;exact F.
Qed.
Print Assumptions from_typing.
