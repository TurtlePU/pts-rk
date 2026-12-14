(** Recover an accepted ORIGINAL substitution in a model sized by its
    scoped inputs. Construct the operation independently in data-sized helper
    models, then identify its result by cross-model functionality. No relation
    between source and destination carriers and no target fact is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticNaturalInjectivity ArithmeticNaturalTotality ArithmeticNumericEnvelopes
 ArithmeticNumericSlack ArithmeticCallBounds ArithmeticCallEnvelope ArithmeticNumericFiniteModel.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax
 ArithmeticRawSubstitutionModelSyntax ArithmeticRawSubstitutionModels ArithmeticSubstitutionFunctionality
 ArithmeticScopeModelRecovery ArithmeticScopeCarrier ArithmeticOriginalModelExistence ArithmeticFactTransport
 ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticFiniteSetActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticQuantifierBlocks.
Module ArithmeticSubstitutionModelRecovery.
Import ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules.
Import ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallBounds.ArithmeticCallBounds.


Definition cross_unique G B R W T k v t u z
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HU:derives G (fact R (Succ B) Substitute [k;v;t;u]))
 (HZ:derives G (fact T (Succ W) Substitute [k;v;t;z])) : derives G (Eq u z).
Proof.
 eapply or_elim;[exact (compare G B W)| |].
 - eapply ArithmeticSubstitutionFunctionality.substitution_unique;[relax MT| |relax HZ].
   eapply ArithmeticModelCarrier.original_fact;[apply here|relax MR|relax MT|relax HU].
 - eapply ArithmeticSubstitutionFunctionality.substitution_unique;[relax MR|relax HU|].
   eapply ArithmeticModelCarrier.original_fact;[apply forget_successor,here|relax MT|relax MR|relax HZ].
Defined.
Definition from_certificate G P B R W T n k v t u
 (MP:derives G (model (ArithmeticRawSubstitutionSetup.target_bound P)
   (ArithmeticRawSubstitutionSetup.target_table P) (Succ (ArithmeticRawSubstitutionSetup.target_bound P))))
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticRawSubstitutionSetup.target_bound P) W))
 (HF:derives G (fact R (Succ B) Substitute [k;v;t;u]))
 (HT:derives G (ArithmeticRawSubstitutionSyntax.certificate P n k v t)) :
 derives G (fact T (Succ W) Substitute [k;v;t;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S MP) as PP;rewrite model_rename in PP.
 pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite model_rename in PT.
 pose proof (renaming _ _ Datatypes.S HC) as PC;cbn [rename_formula] in PC.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 eapply ex_elim;[exact HT|];unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?D _=>
 assert (HXport:derives D (fact (shift_term T) (Succ (shift_term W)) Substitute
   [shift_term k;shift_term v;shift_term t;Var 0])) by
 (eapply ArithmeticModelCarrier.original_fact;[relax PC|relax PP|relax PT|eapply and_right;eapply and_right;apply here]);
 assert (EQport:derives D (Eq (Var 0) (shift_term u))) by
 (apply symmetry;eapply cross_unique;[relax PR|relax PT|relax PF|exact HXport]) end.
 eapply ArithmeticFactTransport.transport;[|exact HXport].
 repeat split;try apply eq_reflexivity;exact EQport.
Defined.
Definition from_point G A S B R W T n k v t u D E F H J
 (HP:derives G (ArithmeticRawSubstitutionModelSyntax.point A S n v k t D E F H J))
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target A) W))
 (HF:derives G (fact R (Succ B) Substitute [k;v;t;u])) :
 derives G (fact T (Succ W) Substitute [k;v;t;u]).
Proof.
 do 4 (apply and_right in HP).
 eapply (from_certificate G (ArithmeticRawSubstitutionModelSyntax.instance A S n v D E F H J));[exact (and_left _ _ _ HP)|exact MR|exact MT|exact HC|exact HF|exact (and_right _ _ _ HP)].
Defined.
Definition from_package G A S B R W T n k v t u
 (HP:derives G (ArithmeticRawSubstitutionModelSyntax.package A S n v k t))
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (ArithmeticRawSubstitutionModelSyntax.target A) W))
 (HF:derives G (fact R (Succ B) Substitute [k;v;t;u])) :
 derives G (fact T (Succ W) Substitute [k;v;t;u]).
Proof.
 pose proof (push 5 (ArithmeticRawSubstitutionModelSyntax.storage A) G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
 pose proof (push 5 (ArithmeticRawSubstitutionModelSyntax.storage A) G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 5 (ArithmeticRawSubstitutionModelSyntax.storage A) G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename in PC.
 pose proof (push 5 (ArithmeticRawSubstitutionModelSyntax.storage A) G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 unfold ArithmeticRawSubstitutionModelSyntax.package in HP.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HP].
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 eapply from_point;[apply here|relax PR|relax PT|relax PC|relax PF].
Defined.
Definition syntax_limit A:=ArithmeticScopeModelRecovery.capacity (ArithmeticScopeCarrier.scope_limit (Succ A)).
Definition size A:=ArithmeticRawSubstitutionModelSyntax.target (syntax_limit A).
Lemma syntax_limit_rename A f : rename_term f (syntax_limit A)=syntax_limit (rename_term f A).
Proof. unfold syntax_limit;rewrite ArithmeticScopeModelRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma syntax_limit_subst A f : subst_term f (syntax_limit A)=syntax_limit (subst_term f A).
Proof. unfold syntax_limit;rewrite ArithmeticScopeModelRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma size_rename A f : rename_term f (size A)=size (rename_term f A).
Proof. unfold size;rewrite ArithmeticRawSubstitutionModelSyntax.target_rename,syntax_limit_rename;reflexivity. Qed.
Lemma size_subst A f : subst_term f (size A)=size (subst_term f A).
Proof. unfold size;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,syntax_limit_subst;reflexivity. Qed.
Definition with_small G B R W T A S n k v t u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (MS:derives G (model (syntax_limit A) S (Succ (syntax_limit A))))
 (HC:derives G (Le (size A) W)) (HK:derives G (Le k n))
 (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
 (HV:derives G (fact R (Succ B) Scope [n;v]))
 (HF:derives G (fact R (Succ B) Substitute [k;v;t;u]))
 (BN:derives G (Le n A)) (BT:derives G (Le t A)) (BV:derives G (Le v A)) :
 derives G (fact T (Succ W) Substitute [k;v;t;u]).
Proof.
 eapply from_package;[|exact MR|exact MT|exact HC|exact HF].
 eapply ArithmeticRawSubstitutionModels.construct;[exact MS|exact HK| |].
 - eapply ArithmeticScopeModelRecovery.from_fields;[exact MR|exact MS|apply reflexive|exact HS|apply successor_monotone;exact BN|apply successor_right;exact BT].
 - eapply ArithmeticScopeModelRecovery.from_fields;[exact MR|exact MS|apply reflexive|exact HV|apply successor_right;exact BN|apply successor_right;exact BV].
Defined.
Definition recover G B R W T A n k v t u
 (MR:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (size A) W)) (HK:derives G (Le k n))
 (HS:derives G (fact R (Succ B) Scope [Succ n;t]))
 (HV:derives G (fact R (Succ B) Scope [n;v]))
 (HF:derives G (fact R (Succ B) Substitute [k;v;t;u]))
 (BN:derives G (Le n A)) (BT:derives G (Le t A)) (BV:derives G (Le v A)) :
 derives G (fact T (Succ W) Substitute [k;v;t;u]).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PMR;rewrite model_rename in PMR.
 pose proof (renaming _ _ Datatypes.S MT) as PMT;rewrite model_rename in PMT.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;cbn [rename_formula] in PHC;rewrite size_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HK) as PHK;cbn [rename_formula rename_term] in PHK.
 pose proof (renaming _ _ Datatypes.S HS) as PHS;rewrite fact_rename in PHS;cbn [map rename_term] in PHS.
 pose proof (renaming _ _ Datatypes.S HV) as PHV;rewrite fact_rename in PHV;cbn [map rename_term] in PHV.
 pose proof (renaming _ _ Datatypes.S HF) as PHF;rewrite fact_rename in PHF;cbn [map rename_term] in PHF.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;cbn [rename_formula rename_term] in PBN.
 pose proof (renaming _ _ Datatypes.S BT) as PBT;cbn [rename_formula rename_term] in PBT.
 pose proof (renaming _ _ Datatypes.S BV) as PBV;cbn [rename_formula rename_term] in PBV.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (syntax_limit A) (Succ (syntax_limit A)))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply with_small;[relax PMR|relax PMT|eapply and_right;apply here|relax PHC|relax PHK|relax PHS|relax PHV|relax PHF|relax PBN|relax PBT|relax PBV].
Defined.
End ArithmeticSubstitutionModelRecovery.
Print Assumptions ArithmeticSubstitutionModelRecovery.cross_unique.
Print Assumptions ArithmeticSubstitutionModelRecovery.recover.
