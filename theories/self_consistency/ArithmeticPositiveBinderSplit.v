(** The ordinary result exactly identifies the noncontracting case, irrespective
    of the grades or shapes of the substituted entries. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticPrefixRules ArithmeticLocalAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax
 ArithmeticUniformRawReplacement ArithmeticFusedZeroReentry ArithmeticFusedZeroReplaySyntax ArithmeticRawReplacementProgram
 ArithmeticPositiveBinderReplay ArithmeticSourceModelWitnesses ArithmeticSourcePremiseInduction.
Module ArithmeticPositiveBinderSplit.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.

Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition eq_normal G P n u v (E:derives G (Eq u v)) (N:derives G (normal P n v)):derives G (normal P n u).
Proof. eapply ArithmeticFactTransport.transport;[|exact N];split;[apply eq_reflexivity|split;[apply symmetry;exact E|exact tt]]. Defined.
Definition normal_result G S N p (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (EN:derives G (environment S (p 1) (p 3))):derives G (normal S (p 1) (p 5)).
Proof. eapply ArithmeticHereditaryNormal.replace_normal;[get H|get H|exact EN]. Defined.
Definition alternatives S N p u:=Or (And (normal S (p 1) u) (ArithmeticPositiveBinderReplay.success N p u)) (And (Not (normal S (p 1) u)) (Not (Eq u (p 5)))).
Definition split G S N p T u (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (EN:derives G (environment S (p 1) (p 3))) (O:derives G (ArithmeticPositiveBinderReplay.ordinary N p T u)):
 derives G (alternatives S N p u).
Proof.
 unfold alternatives;eapply or_elim;[apply (classical _ (normal S (p 1) u))| |].
 - apply or_left,and_intro;[apply here|eapply ArithmeticPositiveBinderReplay.replay;[apply under;exact H|apply under;exact O|apply here]].
 - apply or_right,and_intro;[apply here|apply imp_intro;eapply imp_elim;[apply under;apply here|]].
   eapply eq_normal;[apply here|do 2 apply under;exact (normal_result _ _ _ _ H EN)].
Defined.
Definition observe G S N p B (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (EN:derives G (environment S (p 1) (p 3)))
 (C:forall J f T u,ArithmeticSourceModelWitnesses.extends G J f->derives J (ArithmeticPositiveBinderReplay.ordinary (rename_parameters f N) (acted f p) T u)->
 derives J (alternatives (rename_parameters f S) (rename_parameters f N) (acted f p) u)->derives J (rename_formula f B)):derives G B.
Proof.
 apply (ArithmeticPositiveBinderReplay.open_raw _ _ _ _ _ H);intros J f T u m O;apply (C J f T u m O).
 pose proof (m _ H) as H1;rewrite ArithmeticPositiveBinderReplay.request_rename in H1;pose proof (m _ EN) as E1;rewrite environment_rename in E1;exact (split _ _ _ _ _ _ H1 E1 O).
Defined.
Definition zero_inputs G S N p z (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (EN:derives G (environment S (p 1) (p 3)))
 (Z:derives G (ArithmeticTypedEnvironmentSyntax.replaced S Zero (p 1) (p 3) (p 4) z)):
 derives G (ArithmeticFusedZeroReentry.inputs S N (p 0) (p 1) (p 2) (p 3) (p 4) z).
Proof. unfold ArithmeticFusedZeroReentry.inputs;repeat (apply and_intro;[first [exact Z|exact EN|get H]|]);get H. Defined.
Definition ordinary_zero G S N p T u z (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (EN:derives G (environment S (p 1) (p 3))) (O:derives G (ArithmeticPositiveBinderReplay.ordinary N p T u))
 (Z:derives G (ArithmeticTypedEnvironmentSyntax.replaced S Zero (p 1) (p 3) (p 4) z)):derives G (Eq u z).
Proof.
 pose proof (zero_inputs _ _ _ _ _ H EN Z) as X.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G (worker_bound S) (syntax_table S) (Succ (syntax_bound S)) (Succ (worker_bound S)))|].
 pose proof (renaming _ _ Datatypes.S X) as X1;rewrite ArithmeticFusedZeroReentry.inputs_rename in X1;pose proof (renaming _ _ Datatypes.S O) as O1;rewrite ArithmeticPositiveBinderReplay.ordinary_rename in O1.
 eapply (ArithmeticFusedZeroReentry.compare_raw _ (rename_parameters Datatypes.S S) (rename_parameters Datatypes.S N) (shift_term (p 0)) _ (shift_term (p 2)) _ _ _ (Var 0) (shift_term T));
 [apply under;exact X1|eapply and_right;apply here|apply under;get O1|apply under;get O1].
Defined.
Definition from_rank_zero G S N p z (H:derives G (ArithmeticPositiveBinderReplay.request S N p)) (EN:derives G (environment S (p 1) (p 3)))
 (Z:derives G (ArithmeticTypedEnvironmentSyntax.replaced S Zero (p 1) (p 3) (p 4) z)):
 derives G (And (Eq z (p 5)) (ArithmeticTypedEnvironmentSyntax.replaced N (p 6) (p 1) (p 3) (p 4) (p 5))).
Proof.
 apply (ArithmeticPositiveBinderReplay.open_raw _ _ _ _ _ H);intros J f T u m O;pose proof (m _ H) as H1;rewrite ArithmeticPositiveBinderReplay.request_rename in H1;
 pose proof (m _ EN) as E1;rewrite environment_rename in E1;pose proof (m _ Z) as Z1;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in Z1.
 pose proof (ordinary_zero _ _ _ _ _ _ _ H1 E1 O Z1) as EQ.
 assert (NZ:derives J (normal (rename_parameters f S) (rename_term f (p 1)) (rename_term f z))) by (eapply ArithmeticHereditaryNormal.replace_normal;[get H1|exact Z1|exact E1]).
 pose proof (ArithmeticPositiveBinderReplay.replay _ _ _ _ _ _ H1 O (eq_normal _ _ _ _ _ EQ NZ)) as RX.
 cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename;apply and_intro;[eapply transitivity;[apply symmetry;exact EQ|eapply and_left;exact RX]|eapply and_right;exact RX].
Defined.
End ArithmeticPositiveBinderSplit.
Print Assumptions ArithmeticPositiveBinderSplit.observe.
Print Assumptions ArithmeticPositiveBinderSplit.from_rank_zero.
