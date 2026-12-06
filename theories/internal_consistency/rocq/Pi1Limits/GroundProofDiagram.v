(** Fix the original diagram sentence first. Every triple falsifying its
    bounded arithmetic matrix yields a primitive R refutation of that very
    sentence, with one common bound on all intermediate PTS formula ranks. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require FiniteFold.
From ModelData Require Lookup.
From Uniform Require Language Certificates.
From FiniteReflection Require Reading.
From CutTransfer Require Prefix.
From Hw Require FullNATInterpretation.
From Pi1Reflection Require DiagramMatrix.
From Pi1Limits Require GroundEmitRules GroundDegreeCases.
From Pi1Limits Require Import GroundProofRanks GroundProofSubstitution GroundProofLogic GroundProofMatrix.
Import FirstOrder FunctionalSyntax ListNotations.
Unset Implicit Arguments.
Definition row n (c b x y:term n):bounded(Lookup.row c b x y).
Proof. unfold Lookup.row,Lookup.template,Certificates.row,Language.witness.
 cbn [Language.fm Language.tm Language.up Language.set Lookup.slots]. apply (ex_ b);constructor. Defined.
Definition read n (top c b env:term n) p:bounded(Reading.read top c b env p).
Proof. revert n top c b env;induction p;intros;cbn [Reading.read];try apply row.
 - constructor;auto.
 - constructor;[auto|constructor].
 - constructor;auto.
Defined.
Definition test n (top c b env:term n) g:bounded(Reading.test top c b env g).
Proof. revert n top c b env;induction g;intros;cbn [Reading.test];[apply read|constructor;auto|constructor;auto]. Defined.
Definition typed g p : bounded(DiagramMatrix.body g p).
Proof. unfold DiagramMatrix.body. constructor;[apply test|apply read]. Defined.
Definition coords top period data : Fin 3->nat := fin_match data (fin_match period (fin_match top (fun _=>0))).
Definition all_three (p:formula 3) : formula 0 := universal(universal(universal p)).
Lemma three G (p:formula 3) top c b k (h:ticket k G(all_three p)) :
 ticket k G(ground p (coords top c b) 0).
Proof.
 pose proof(inst _ (numeral top) k h)as first.
 pose proof(inst _ (numeral c) k first)as second.
 pose proof(inst _ (numeral b) k second)as third.
 unfold instantiate in third;cbn [fsubst] in third;rewrite !formulas in third.
 destruct third as [d paid]. unfold ground.
 match type of d with GroundEmitRules.derives _ (fsubst ?sub p) =>
  assert (same: fsubst sub p = fsubst(digits 0(coords top c b))p)
   by (apply fsubst_ext;intro i;repeat match goal with j:Fin _ |- _ => dependent elimination j end; unfold coords,digits;cbn [fin_match lift_sub tsubst trename eq_rect]; rewrite ?FiniteFold.rename_numeral,?FiniteFold.subst_numeral;reflexivity) end.
 exists(eq_rect _ (GroundEmitRules.derives G) d _ same). now rewrite cast.
Defined.
Definition ceiling g p := Nat.max (projT1(compile _ (typed g p)))
 (S(GroundDegreeCases.level(Reading.close g p))).
Definition bit_at g p top c b := bit(projT2(compile _ (typed g p))(coords top c b)).
Lemma bit_correct g p top c b : bit_at g p top c b=true <-> truth(DiagramMatrix.body g p)(coords top c b).
Proof. apply correct. Qed.
Theorem refuter g p top c b (bad:bit_at g p top c b=false) :
 @ticket 0 (ceiling g p) [] (neg(Reading.close g p)).
Proof.
 set(P:=DiagramMatrix.body g p);set(v:=coords top c b);set(G:=[Reading.close g p]).
 apply has_neg;[unfold ceiling;lia|]. apply(opposite (ground P v 0) (ceiling g p)).
 - apply three. change(ticket (ceiling g p) G (Reading.close g p)).
   apply assume;[now left|unfold ceiling;lia].
 - pose proof(issue (projT2(compile _ (typed g p))v) 0 G) as no.
   unfold bit_at in bad;fold v in bad;rewrite bad in no.
   eapply lift;[apply Nat.le_max_l|exact no].
Defined.
Theorem canonical phi margin stage top period data
 (bad:~truth(DiagramMatrix.body(Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi))(coords top period data)) :
 @ticket 0 (ceiling (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi)) []
   (neg(Reading.close (Prefix.stage stage)(FullNATInterpretation.full_nat_translation margin phi))).
Proof. apply(refuter _ _ top period data). destruct(bit_at _ _ _ _ _)eqn:e;[exfalso;apply bad,bit_correct,e|reflexivity]. Defined.
Print Assumptions bit_correct.
Print Assumptions refuter.
Print Assumptions canonical.
