(** Truth of an Hw universal at a physical assignment word. The quantifier
    ranges over the whole selected cut and extends the actual word. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax.
From Robinson Require Import FiniteFold.
From UniformLogic Require Branch.
From ModelChoice Require Virtual Moves.
From ClosedCut Require Laws Carrier Stabilizer Pair.
From ClosedGen Require Physical Meaning Update.
Import FirstOrder FunctionalSyntax ListNotations.
Module H := Hw.Syntax.
Local Abbreviation lift := (trename fsucc).
Local Abbreviation fresh := (variable fzero).
Local Abbreviation mem := Physical.guard.

Definition sat L I {n} (bank : nat -> term n) word p :=
  Meaning.direct L I bank [] word p.
Definition extensions L I {n} (bank : nat -> term n) word p :=
  universal (implication (mem L fresh)
    (sat L I (Meaning.raised bank) (Pair.cons fresh (lift word)) p)).
Lemma sat_sub L I p {n m} (f:Fin n -> term m) b c w
 (same:forall i, tsubst f (b i)=c i) :
 fsubst f (sat L I b w p)=sat L I c (tsubst f w) p.
Proof. exact (Meaning.direct_sub L I p b [] w f c same). Qed.

Lemma point L I p {n} G (bank : nat -> term n) x s
 (state:Update.state L G x s) :
 derives G (iff (Meaning.direct L I bank [x] s p)
                (sat L I bank (Pair.cons x s) p)).
Proof.
 pose proof (Update.formula L I p n G bank [] x s state) as E.
 exact (conjunction_intro _ _ _ _ (conjunction_right _ _ _ _ E) (conjunction_left _ _ _ _ E)).
Qed.

Theorem commute L I p {n} G (bank:nat->term n) word
 (closed:derives G(Virtual.closed(Laws.extend L))) (assignment:derives G(mem L word)) :
 derives G(iff(sat L I bank word (H.All p))(extensions L I bank word p)).
Proof.
 apply Update.all_iff.
 apply conjunction_intro;apply implication_intro;apply implication_intro.
 all: let J := match goal with |-derives ?J _ => J end in
   assert (inc:Moves.include G J fsucc) by (intros A ha;right;right;now apply in_map);
   assert (state:Update.state L J fresh (lift word))
     by (constructor; [exact(Stabilizer.closed_move _ _ _ _ _ inc closed)|apply here_rule|
                       exact(Stabilizer.move _ _ _ _ _ fsucc inc assignment)]).
 all: pose proof (point L I p _ (Meaning.raised bank) _ _ state) as transport.
 - eapply implication_elim; [exact(conjunction_left _ _ _ _ transport)|].
   eapply implication_elim;[apply under,here_rule|apply here_rule].
 - eapply implication_elim; [exact(conjunction_right _ _ _ _ transport)|].
   eapply implication_elim;[apply under,here_rule|apply here_rule].
Qed.

Print Assumptions commute.
