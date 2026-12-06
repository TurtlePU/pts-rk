(** Any closed term at one axiom stage can itself be reused at all later
    stages. The argument does not inspect its provenance or the H formula. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From Interpretation_of_R Require DirectRStructural.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Interpretation_of_R.functional Require DirectRTheorem7.
From Robinson Require Import FiniteFold.
From RankPrefix Require Bounded.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix Transfer.
Import FirstOrder FunctionalSyntax ListNotations.
Lemma lift_guard g h p (enough:Prefix.entails h g) :
 @derives 0 [] (implication(Reading.close g p)(Reading.close h p)).
Proof.
 apply implication_intro,universal_intro,universal_intro,universal_intro,implication_intro.
 pose proof(here_rule [] (Reading.close g p))as old.
 pose proof(Bounded.fresh_body _ _ (Bounded.fresh_body _ _ (Bounded.fresh_body _ _ old)))as opened.
 eapply implication_elim;[eapply under;exact opened|].
 apply enough,here_rule.
Qed.
Definition promote p i j (enough:i<=j) (old:Transfer.closed_at(Transfer.diagram_type i p)) :
 Transfer.closed_at(Transfer.diagram_type j p).
Proof.
 pose proof(@lift_guard _ _ p (@Prefix.weaken_index i j enough))as h.
 destruct(DirectRTheorem7.Theorem7.effective_deduction _ h)as [f wt].
 destruct old as [t typing];exists(app f t).
 exact(DirectRStructural.Structural.arrow_application ε _ _ _ _ wt typing).
Defined.
Definition eventually p b (old:Transfer.closed_at(Transfer.diagram_type b p)) : Transfer.family p :=
 existT _ b (fun j enough => @promote _ _ _ enough old).
Print Assumptions promote.
Print Assumptions eventually.
