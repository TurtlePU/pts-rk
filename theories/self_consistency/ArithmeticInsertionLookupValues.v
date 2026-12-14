(** Constructive lookup transport through insertion: base, zero, and
    successor cases. No successful target lookup is supplied as a premise. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors
  ArithmeticEnvironmentLookupViews ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentInsertionProgram
  ArithmeticEnvironmentInsertionBounds ArithmeticInsertionLookupSyntax.
Module ArithmeticInsertionLookupValues.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction
  ArithmeticInsertionLookupSyntax.ArithmeticInsertionLookupSyntax.
Definition positive_zero G i (H:derives G (Le (Succ i) Zero)) : derives G Bot.
Proof. eapply imp_elim;[apply arithmetic,successor_nonzero|eapply forward;[apply arithmetic,order_zero|exact H]]. Defined.
Definition output_bound G W T E i u (HG:derives G (get T (Succ W) E i u)) : derives G (Le u W).
Proof. apply reflects;exact (field_bound G T (Succ W) (slot EnvGet) [E;i;u] 2 HG). Defined.
Definition base_value G W R d T Y U E v i u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (HF:derives G (Le (binary GExtend E v) W))
  (HG:derives G (get T (Succ W) E i u)) : derives G (result Y U Zero (binary GExtend E v) i u).
Proof.
  unfold result;apply and_intro;apply imp_intro.
  - apply false_elim;eapply positive_zero;apply here.
  - eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact MU| |].
    + eapply ArithmeticEnvironmentInsertionBounds.export;[apply under;exact MT|apply under;exact MU|apply under;exact HC|apply under;exact HG].
    + eapply head_bound;[apply under;exact HF| | |apply under;exact HC].
      * apply under;exact (ArithmeticEnvironmentInsertionBounds.lookup_successor_bound G W T E i u HG).
      * apply under;exact (output_bound G W T E i u HG).
Defined.
Definition step_zero_value G W R d T Y U k E F v u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (HF:derives G (Le (binary GExtend F v) W))
  (HG:derives G (get T (Succ W) (binary GExtend E v) Zero u)) :
  derives G (result Y U (Succ k) (binary GExtend F v) Zero u).
Proof.
  pose proof (ArithmeticEnvironmentLookupViews.zero_value G W R d T (Succ W) E v u MT HG) as HE.
  unfold result;apply and_intro;apply imp_intro.
  - eapply transport;[|eapply ArithmeticHereditaryConstructors.get_zero;[apply under;exact MU|]].
    + split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply symmetry;apply under;exact HE|exact tt]]].
    + eapply head_bound;[apply under;exact HF|apply zero| |apply under;exact HC].
      eapply transitive;[apply forget_successor,second_bound|apply under;exact HF].
  - apply false_elim;eapply positive_zero;apply here.
Defined.
Definition step_successor_value G W R d T V I Y U k E F v i u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (HC:derives G (Le (limit W) Y)) (HF:derives G (Le (binary GExtend F v) W))
  (BK:derives G (Le k W)) (HP:derives G (at_code W T V I Y U i))
  (HI:derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ V) k E F))
  (HG:derives G (get T (Succ W) (binary GExtend E v) (Succ i) u)) :
  derives G (result Y U (Succ k) (binary GExtend F v) (Succ i) u).
Proof.
  pose proof (ArithmeticEnvironmentLookupViews.successor_view G W R d T (Succ W) E v i u MT HG) as HQ.
  assert (BF:derives G (Le F W)) by (eapply transitive;[apply forget_successor,first_bound|exact HF]).
  pose proof (use_at G W T V I Y U i k E F u HP BK BF HI HQ) as HV.
  pose proof (ArithmeticEnvironmentInsertionBounds.lookup_successor_bound G W T (binary GExtend E v) (Succ i) u HG) as BI.
  pose proof (output_bound G W T (binary GExtend E v) (Succ i) u HG) as BU.
  unfold result;apply and_intro;apply imp_intro.
  - eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact MU| |].
    + eapply imp_elim;[eapply and_left;apply under;exact HV|apply reflects,here].
    + eapply head_bound;[apply under;exact HF|apply forget_successor;apply under;exact BI|apply under;exact BU|apply under;exact HC].
  - eapply ArithmeticHereditaryConstructors.get_successor;[apply under;exact MU| |].
    + eapply imp_elim;[eapply and_right;apply under;exact HV|apply reflects,here].
    + eapply head_bound;[apply under;exact HF|apply under;exact BI|apply under;exact BU|apply under;exact HC].
Defined.
End ArithmeticInsertionLookupValues.
Print Assumptions ArithmeticInsertionLookupValues.base_value.
Print Assumptions ArithmeticInsertionLookupValues.step_zero_value.
Print Assumptions ArithmeticInsertionLookupValues.step_successor_value.
