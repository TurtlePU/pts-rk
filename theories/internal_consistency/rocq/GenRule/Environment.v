(** A word represents an assignment at depth d when each of its d live
    positions has an admitted value. Word and entries range over the cut. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Laws Carrier Stabilizer Pair.
From ClosedGen Require Physical Lookup.
Import FirstOrder FunctionalSyntax ListNotations.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation fresh := (variable fzero).
Local Abbreviation mem := Physical.guard.
Local Abbreviation lhs a := (conjunction_left _ _ _ _ a).
Local Abbreviation rhs a := (conjunction_right _ _ _ _ a).
Definition entry L {n} i (w:term n) :=
 existential(conjunction(mem L fresh)(Lookup.slot i (lift w) fresh)).
Fixpoint fields L {n} d (w:term n) : formula n :=
 match d with O=>equal zero zero | S j=>conjunction(fields L j w)(entry L j w) end.
Definition word L {n} d (w:term n) := conjunction(mem L w)(fields L d w).

Lemma entry_sub L {n m} i (f:Fin n->term m) w :
 fsubst f(entry L i w)=entry L i(tsubst f w).
Proof. unfold entry,mem;cbn [fsubst];rewrite Virtual.test_sub,Lookup.slot_sub,lift_tm;reflexivity. Qed.
Lemma word_sub L {n m} d (f:Fin n->term m) w :
 fsubst f(word L d w)=word L d(tsubst f w).
Proof. unfold word,mem;cbn [fsubst];rewrite Virtual.test_sub;f_equal.
 induction d;cbn [fields fsubst tsubst];[reflexivity|now rewrite IHd,entry_sub]. Qed.
Lemma entry_ren L {n m} i (f:Fin n->Fin m) w :
 frename f(entry L i w)=entry L i(trename f w).
Proof. unfold entry,mem;cbn [frename];rewrite Virtual.test_ren,Lookup.slot_ren,Cut.lift_rename;reflexivity. Qed.
Lemma word_ren L {n m} d (r:Fin n->Fin m) w :
 frename r(word L d w)=word L d(trename r w).
Proof. unfold word,mem;cbn [frename];rewrite Virtual.test_ren;f_equal.
 induction d;cbn [fields frename trename];[reflexivity|rewrite IHd].
 unfold entry,mem;cbn [frename];rewrite Virtual.test_ren,Lookup.slot_ren,Cut.lift_rename;reflexivity. Qed.
Lemma member_at L {n} G d (w:term n) i (inside:i<d) (ok:derives G(fields L d w)):
 derives G(entry L i w).
Proof. induction d;[lia|]. destruct (Nat.eq_dec i d)as [->|ne];[exact(rhs ok)|].
 apply IHd;[lia|exact(lhs ok)]. Qed.
Lemma construct L {n} G d (w:term n) (all:forall i,i<d->derives G(entry L i w)):
 derives G(fields L d w).
Proof. induction d;cbn [fields];[apply equality_refl|].
 apply conjunction_intro;[apply IHd;intros;apply all;lia|apply all;lia]. Qed.
Lemma put L {n} G i (w x:term n) (ad:derives G(mem L x))
 (hit:derives G(Lookup.slot i w x)) : derives G(entry L i w).
Proof. apply(existential_intro _ _ _ x);unfold instantiate,mem;cbn [fsubst];
 rewrite Virtual.test_sub,Lookup.slot_sub,instance_shift_term;exact(conjunction_intro _ _ _ _ ad hit). Qed.

Theorem push L {n} G d (x w:term n) (cl:derives G(Virtual.closed(Laws.extend L)))
 (ad:derives G(mem L x))(old:derives G(word L d w)):
 derives G(word L (S d)(Pair.cons x w)).
Proof.
 apply conjunction_intro;[apply (Pair.extend L);[exact cl|exact ad|exact(lhs old)]|].
 apply construct;intros [|i] hi.
 - apply(put _ _ _ _ x ad).
   apply(implication_elim _ _ _ _ (rhs(Lookup.update L G x w x 0 cl ad (lhs old)))),equality_refl.
 - pose proof(member_at L G d w i ltac:(lia)(rhs old))as witness.
   eapply existential_elim;[exact witness|].
   match goal with |-derives ?J _ => assert(inc:Moves.include G J fsucc)
      by (intros A ha;right;now apply in_map) end.
   rewrite entry_ren.
   apply(put _ _ _ _ fresh (lhs(here_rule _ _))).
   eapply implication_elim;[apply(rhs(Lookup.update L _ (lift x)(lift w)fresh(S i)
    (Stabilizer.closed_move _ _ _ _ _ inc cl)
    (Stabilizer.move _ _ _ _ _ fsucc inc ad)(Stabilizer.move _ _ _ _ _ fsucc inc(lhs old))))|
    exact(rhs(here_rule _ _))].
Qed.
Print Assumptions push.
