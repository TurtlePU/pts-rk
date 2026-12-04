(** Normality of actual single and lifted finite substitution environments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticFactTransport
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticNormalizedFacts
  ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentInvariantConstructors ArithmeticNormalEnvironmentBounds ArithmeticNormalIdentity
  ArithmeticNormalEnvironmentShift ArithmeticPushEnvironmentViews ArithmeticLiftedEnvironmentSyntax.
Module ArithmeticNormalEnvironmentConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticNormalEnvironmentBounds.ArithmeticNormalEnvironmentBounds ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax.
Definition from_identity G B V W L R N A T n u E H
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) (BH:derives G (Le H W))
  (HU:derives G (fact N (Succ V) Lookup [n;u]))
  (HI:derives G (fact T (Succ W) (slot Identity) [n;E])) (HE:derives G (Eq H (binary GExtend E u))) :
  derives G (fact A (Succ L) Context [n;H]).
Proof.
  pose proof (ArithmeticNormalIdentity.identity_normal G B V W L R N A T n E MR MN MA MT HB HI) as HN.
  assert (HF:derives G (ArithmeticEnvironmentInvariantProgram.fact A (Succ L) n (binary GExtend E u))).
  { eapply ArithmeticEnvironmentInvariantConstructors.extension;[exact MA|exact HN|exact HU|].
    eapply invariant_head;[exact HB| |eapply left_equality;[exact HE|exact BH]].
    apply successor_right,reflects;exact (field_bound G T (Succ W) (slot Identity) [n;E] 0 HI). }
  eapply transport;[|exact HF];split;[apply eq_reflexivity|split;[apply symmetry;exact HE|exact tt]].
Defined.
Definition single_normal G B V W L R N A T n u H
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L W)) (HU:derives G (fact N (Succ V) Lookup [n;u]))
  (HP:derives G (fact T (Succ W) (slot Push) [Zero;n;u;H])) : derives G (fact A (Succ L) Context [n;H]).
Proof.
  pose proof (reflects G _ _ (field_bound G T (Succ W) (slot Push) [Zero;n;u;H] 3 HP)) as BH.
  pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ S MN) as PN;rewrite ArithmeticNormalizedFacts.model_rename in PN.
  pose proof (renaming _ _ S MA) as PA;rewrite ArithmeticEnvironmentInvariantProgram.model_rename in PA.
  pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticHereditaryFacts.model_rename in PT.
  pose proof (renaming _ _ S HB) as PB;rewrite cover_rename in PB.
  pose proof (renaming _ _ S BH) as PH;cbn [rename_formula] in PH.
  pose proof (renaming _ _ S HU) as PU;rewrite fact_rename in PU;cbn [map] in PU.
  eapply ex_elim;[exact (ArithmeticPushEnvironmentViews.base_view G W R (Succ B) T n u H MT HP)|].
  unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
  eapply from_identity;[apply under;exact PR|apply under;exact PN|apply under;exact PA|apply under;exact PT|
    apply under;exact PB|apply under;exact PH|apply under;exact PU| |].
  - eapply and_right;eapply and_right;apply here.
  - eapply and_left;eapply and_right;apply here.
Defined.
Definition lifted_normal G B V W L D R N A T n E F
  (MR:derives G (model B R (Succ B))) (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ B) N (Succ V)))
  (MA:derives G (ArithmeticEnvironmentInvariantProgram.model Lookup L N (Succ V) A (Succ L)))
  (MT:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
  (HB:derives G (cover B V W L D)) (BN:derives G (Le n D)) (BF:derives G (Le (lifted F) W))
  (HN:derives G (fact A (Succ L) Context [n;E]))
  (HS:derives G (fact T (Succ W) (slot EnvShift) [E;F])) : derives G (fact A (Succ L) Context [Succ n;lifted F]).
Proof.
  eapply ArithmeticEnvironmentInvariantConstructors.extension;[exact MA| | |].
  - eapply ArithmeticNormalEnvironmentShift.shift_normal;[exact MR|exact MN|exact MA|exact MT|eapply lower;[exact HB|exact BN]|exact HN|exact HS].
  - eapply fresh;[exact MR|exact MN|exact HB|exact BN|].
    eapply transitive;[apply forget_successor,second_bound|exact BF].
  - eapply invariant_head;[exact HB|apply successor_monotone;exact BN|exact BF].
Defined.
End ArithmeticNormalEnvironmentConstructors.
Print Assumptions ArithmeticNormalEnvironmentConstructors.single_normal.
Print Assumptions ArithmeticNormalEnvironmentConstructors.lifted_normal.
