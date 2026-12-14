(** Construct the actual successor lookup in a full binder lift, retaining
    its original value Shift and its old finite output bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticHereditaryProgram ArithmeticHereditaryCarrier ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityOperations ArithmeticIteratedEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax ArithmeticBoundedWorkerOperations ArithmeticHereditaryConstructors ArithmeticBoundedWorkerLift ArithmeticBoundedWorkerBounds ArithmeticEnvironmentLookupShiftSyntax ArithmeticEnvironmentLookupShiftConstruction ArithmeticEnvironmentLookupShift.
Module ArithmeticBoundedLiftLookups.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticLiftedEnvironmentSyntax.ArithmeticLiftedEnvironmentSyntax ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax.
Definition result P K F i u:=ArithmeticEnvironmentLookupShiftSyntax.certificate
 (range_bound P) (ArithmeticHereditaryNaturalitySetup.completion_table (transport P))
 (Succ (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)))
 (ArithmeticHereditaryNormalSetup.worker_bound K) (ArithmeticHereditaryNormalSetup.worker_table K) F i u.
Lemma result_bounded P K F i u : bounded (result P K F i u).
Proof. apply ArithmeticEnvironmentLookupShiftSyntax.certificate_bounded. Qed.
Lemma result_rename P K F i u f : rename_formula f (result P K F i u)=result
 (rename_parameters f P) (ArithmeticHereditaryNormalSetup.rename_parameters f K)
 (rename_term f F) (rename_term f i) (rename_term f u).
Proof. unfold result;rewrite ArithmeticEnvironmentLookupShiftSyntax.certificate_rename;reflexivity. Qed.
Lemma result_subst P K F i u f : subst_formula f (result P K F i u)=result
 (subst_parameters f P) (ArithmeticHereditaryNormalSetup.subst_parameters f K)
 (subst_term f F) (subst_term f i) (subst_term f u).
Proof. unfold result;rewrite ArithmeticEnvironmentLookupShiftSyntax.certificate_subst;reflexivity. Qed.
Definition export_lookup G P K F i u
 (MP:derives G (conditions P))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HG:derives G (fact (ArithmeticHereditaryNaturalitySetup.lookup_table (transport P))
 (Succ (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P))) (slot EnvGet) [F;i;u])) : derives G
 (fact (ArithmeticHereditaryNormalSetup.worker_table K) (Succ (ArithmeticHereditaryNormalSetup.worker_bound K)) (slot EnvGet) [F;i;u]).
Proof.
 eapply ArithmeticHereditaryCarrier.two_model_fact;
 [eapply transitive;[exact (lookup_cover G P MP)|exact CW]|
  eapply transitive;[exact (ArithmeticBoundedWorkerOperations.completion_include G P MP)|exact CB]|
  exact (ArithmeticHereditaryNaturalitySetup.original_model G (transport P) (transport_conditions G P MP))|
  exact (ArithmeticHereditaryNormalSetup.original_model G K MK)|
  exact (ArithmeticHereditaryNaturalitySetup.lookup_model G (transport P) (transport_conditions G P MP))|
  exact (ArithmeticHereditaryNormalSetup.worker_model G K MK)|exact HG].
Defined.
Definition export_result G P K F i u
 (MP:derives G (conditions P))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HC:derives G (ArithmeticEnvironmentLookupShiftSyntax.certificate
 (range_bound P) (ArithmeticHereditaryNaturalitySetup.syntax_table (transport P))
 (Succ (ArithmeticHereditaryNaturalitySetup.syntax_bound (transport P)))
 (ArithmeticHereditaryNaturalitySetup.lookup_bound (transport P)) (ArithmeticHereditaryNaturalitySetup.lookup_table (transport P)) F i u)) : derives G (result P K F i u).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite conditions_rename in PMP.
 pose proof (renaming _ _ Datatypes.S MK) as PMK;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in PMK.
 pose proof (renaming _ _ Datatypes.S CB) as PCB;cbn [rename_formula] in PCB.
 pose proof (renaming _ _ Datatypes.S CW) as PCW;cbn [rename_formula] in PCW.
 eapply ex_elim;[exact HC|].
 unfold shift_formula;rewrite result_rename.
 eapply ArithmeticEnvironmentLookupShiftSyntax.introduce;[eapply and_left;apply here| |].
 - eapply (export_lookup _ (rename_parameters Datatypes.S P) (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S K));
   [relax PMP|relax PMK|relax PCB|relax PCW|eapply and_left;eapply and_right;apply here].
 - eapply ArithmeticHereditaryNaturalityOperations.export;
   [eapply transport_conditions;relax PMP|eapply and_right;eapply and_right;apply here].
Defined.
Definition construct G P K n E F i u
 (MP:derives G (conditions P))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HR:derives G (rooted P n E (lifted F)))
 (HF:derives G (ArithmeticBoundedWorkerLift.envshift P E F))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u])) : derives G (result P K (lifted F) (Succ i) u).
Proof.
 eapply export_result;[exact MP|exact MK|exact CB|exact CW|].
 eapply ArithmeticEnvironmentLookupShiftConstruction.successor_value.
 - exact (ArithmeticHereditaryNaturalitySetup.lookup_model G (transport P) (transport_conditions G P MP)).
 - exact (ArithmeticHereditaryNaturalitySetup.lookup_capacity G (transport P) (transport_conditions G P MP)).
 - exact (ArithmeticBoundedWorkerOperations.state_bound G P n E (lifted F) MP HR).
 - eapply transitive;[apply successor_monotone;exact (ArithmeticBoundedWorkerOperations.source_field G P EnvGet [E;i;u] 1 HG)|].
   eapply transitive;[apply successor_right,reflexive|exact (source_ambient_cover G P MP)].
 - exact (ArithmeticEnvironmentLookupShift.lookup_transport G _ _ _ _ _ _ E F i u
    (ArithmeticHereditaryNaturalitySetup.worker_model G (transport P) (transport_conditions G P MP))
    (ArithmeticHereditaryNaturalitySetup.lookup_model G (transport P) (transport_conditions G P MP))
    (ArithmeticHereditaryNaturalitySetup.lookup_capacity G (transport P) (transport_conditions G P MP))
    HF
    (ArithmeticBoundedWorkerOperations.export_source G P EnvGet [E;i;u] MP HG)).
Defined.
Definition fresh G P K n E F
 (MP:derives G (conditions P))
 (MK:derives G (ArithmeticHereditaryNormalSetup.conditions K))
 (CB:derives G (Le (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P)) (ArithmeticHereditaryNormalSetup.syntax_bound K)))
 (CW:derives G (Le (destination_bound P) (ArithmeticHereditaryNormalSetup.worker_bound K)))
 (HR:derives G (rooted P n E (lifted F))) : derives G
 (fact (ArithmeticHereditaryNormalSetup.worker_table K) (Succ (ArithmeticHereditaryNormalSetup.worker_bound K))
 (slot EnvGet) [lifted F;Zero;unary TVar (nc 0)]).
Proof.
 pose proof (ArithmeticBoundedWorkerOperations.state_bound G P n E (lifted F) MP HR) as BF.
 eapply export_lookup;[exact MP|exact MK|exact CB|exact CW|].
 eapply ArithmeticHereditaryConstructors.get_zero;
 [exact (ArithmeticHereditaryNaturalitySetup.lookup_model G (transport P) (transport_conditions G P MP))|].
 eapply ArithmeticEnvironmentLookupShiftConstruction.head_bound;
 [exact BF|apply zero|exact (ArithmeticBoundedWorkerBounds.second_child G P GExtend F (unary TVar (nc 0)) BF)|
 exact (ArithmeticHereditaryNaturalitySetup.lookup_capacity G (transport P) (transport_conditions G P MP))].
Defined.
End ArithmeticBoundedLiftLookups.
Print Assumptions ArithmeticBoundedLiftLookups.construct.

Print Assumptions ArithmeticBoundedLiftLookups.fresh.
