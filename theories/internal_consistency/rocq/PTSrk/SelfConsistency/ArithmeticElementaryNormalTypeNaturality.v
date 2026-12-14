(** Dependent substitution naturality from actual normality, scoped environments,
    original substitution and the three hereditary replacements. Construct
    quotation and paired-environment readback internally. Destination capacity
    depends only on original model carriers, independently of hidden witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackSupportSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticJointReadbackSetup ArithmeticJointReadbackData.
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticRawReplacementProgram
 ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup ArithmeticBoundedClauseSyntax
 ArithmeticWitnessAssignments ArithmeticOrderDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticUniformRawInterchange
 ArithmeticUniformSubstitutionReadback ArithmeticRawReadbackPackage ArithmeticRawInterchangeSyntax
 ArithmeticOriginalModelExistence ArithmeticHereditaryFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryCarrier ArithmeticRawReplacementCarrier ArithmeticSharedEnvironmentCarrier
 ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticReadbackForwardAdapter ArithmeticForwardTransitionBounds ArithmeticForwardReservoir
 ArithmeticFixedTowerReserve ArithmeticHistoryStandardBounds ArithmeticHistoryStandardStart
 ArithmeticTowerSyntax ArithmeticTowerRowSyntax ArithmeticReadbackCommonChain.
From PTSrk.SelfConsistency Require Import ArithmeticReplacementReadbackSquare
 ArithmeticJointReadbackUniformReplacement ArithmeticJointReadbackReplacementInput
 ArithmeticJointReadbackExport ArithmeticEnvironmentReadbackProgram.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackNaturality
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticNormalEnvironmentConstructors ArithmeticNormalEnvironmentBounds
 ArithmeticEnvironmentQuotationModels ArithmeticConstructedEnvironmentQuotation
 ArithmeticEnvironmentQuotationSyntax ArithmeticEnvironmentQuotation
 ArithmeticNormalQuotation ArithmeticQuoteOutputSyntax ArithmeticQuoteEnvelopes
 ArithmeticRelativeModelCarrier ArithmeticCallEnvelope ArithmeticExponentLaws
 ArithmeticNaturalTotality ArithmeticCallBounds ArithmeticEnvironmentInvariantProgram.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryForwardCapacity.
Module ArithmeticElementaryNormalTypeNaturality.


Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Import ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Import ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
(** Normality supplies both identity readbacks. Normality of the actual
 environment and its scoped shift supplies both diagonal environment readbacks.
 The models, quotations and all temporary certificates are constructed in EA.
 f: n,k,E,F,t,u,s,C,t',u',C',source certificate,body/argument/type ranks;
 destination original/normalized carriers and tables. *)
Definition read_size Q:=ArithmeticEnvironmentQuotationModels.read_size (normal_bound Q).
Definition env_size Q:=ArithmeticEnvironmentQuotationModels.env_size (normal_bound Q) (entry_bound Q).
Lemma read_size_rename Q rho : rename_term rho (read_size Q)=read_size (rename_parameters rho Q).
Proof. unfold read_size;rewrite ArithmeticEnvironmentQuotationModels.read_size_rename;reflexivity. Qed.
Lemma env_size_rename Q rho : rename_term rho (env_size Q)=env_size (rename_parameters rho Q).
Proof. unfold env_size;rewrite ArithmeticEnvironmentQuotationModels.env_size_rename;reflexivity. Qed.
Definition read_cover G Q : derives G (Le (normal_bound Q) (read_size Q)).
Proof.
 eapply transitive.
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
   exact (ArithmeticQuoteEnvelopes.input_envelope G (normal_bound Q) (normal_bound Q) (reflexive G _)).
 - apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_increases.
Defined.
Definition instance Q (f:nat->term) U I ct cu : nat->term:=fun i=>match i with
|0=>syntax_bound Q
|1=>read_size Q
|2=>worker_bound Q
|3=>worker_bound Q
|4=>env_size Q
|5=>syntax_table Q
|6=>U
|7=>worker_table Q
|8=>worker_table Q
|9=>I
|10=>f 0
|11=>f 1
|12=>f 2
|13=>f 3
|14=>f 4
|15=>f 5
|16=>f 6
|17=>f 7
|18=>f 8
|19=>f 9
|20=>f 10
|21=>ct
|22=>cu
|23=>f 11
|24=>f 12
|25=>f 13
|26=>f 14
|27=>read_size Q
|28=>read_size Q
|29=>f 15
|30=>f 16
|31=>f 17
|32=>f 18
|_=>Zero end.
Lemma instance_rename Q f U I ct cu rho i : rename_term rho (instance Q f U I ct cu i)=
 instance (rename_parameters rho Q) (fun j=>rename_term rho (f j)) (rename_term rho U) (rename_term rho I) (rename_term rho ct) (rename_term rho cu) i.
Proof. unfold instance;do 33 (destruct i as [|i];[cbn beta iota;rewrite ?read_size_rename,?env_size_rename;reflexivity|]);reflexivity. Qed.
Definition target Q f:=ArithmeticElementaryReadbackNaturality.target (instance Q f Zero Zero Zero Zero).
Definition count Q:=ArithmeticElementaryReadbackNaturality.normal (syntax_bound Q) (read_size Q) (worker_bound Q) (worker_bound Q) (env_size Q).
Definition output Q f:=ArithmeticElementaryReadbackNaturality.output (instance Q f Zero Zero Zero Zero).
Lemma target_rename Q f rho : rename_term rho (target Q f)=target (rename_parameters rho Q) (fun i=>rename_term rho (f i)).
Proof. unfold target;rewrite ArithmeticElementaryReadbackNaturality.target_rename;
 apply ArithmeticElementaryReadbackNaturality.target_ext;intro i;apply instance_rename. Qed.
Lemma count_rename Q rho : rename_term rho (count Q)=count (rename_parameters rho Q).
Proof. unfold count;rewrite ArithmeticElementaryReadbackNaturality.normal_rename,read_size_rename,env_size_rename;reflexivity. Qed.
Lemma output_rename Q f rho : rename_formula rho (output Q f)=output (rename_parameters rho Q) (fun i=>rename_term rho (f i)).
Proof. unfold output;rewrite ArithmeticElementaryReadbackNaturality.output_rename;
 apply ArithmeticElementaryReadbackNaturality.output_ext;intro i;apply instance_rename. Qed.
Definition models Q U I:=ArithmeticEnvironmentQuotationModels.point (normal_bound Q) (syntax_table Q)
 (Succ (syntax_bound Q)) (normal_table Q) (entry_bound Q) (entry_table Q) U I.
Lemma models_rename Q U I rho : rename_formula rho (models Q U I)=models (rename_parameters rho Q) (rename_term rho U) (rename_term rho I).
Proof. unfold models;rewrite ArithmeticEnvironmentQuotationModels.point_rename;reflexivity. Qed.
Definition capacity Q f:=ArithmeticElementaryReadbackNaturality.capacity (instance Q f Zero Zero Zero Zero).
Lemma capacity_rename Q f rho : rename_term rho (capacity Q f)=capacity (rename_parameters rho Q) (fun i=>rename_term rho (f i)).
Proof.
 change (rename_term rho (ArithmeticElementaryForwardCapacity.limit (Add (target Q f) (count Q)))=
 ArithmeticElementaryForwardCapacity.limit (Add (target (rename_parameters rho Q) (fun i=>rename_term rho (f i))) (count (rename_parameters rho Q)))).
 rewrite ArithmeticElementaryForwardCapacity.limit_rename;cbn [rename_term];rewrite target_rename,count_rename;reflexivity.
Qed.
Definition destination Q (f:nat->term):=And (model (f 15) (f 16) (Succ (f 15)))
 (And (ArithmeticNormalizedFacts.model (f 17) (f 16) (Succ (f 15)) (f 18) (Succ (f 17)))
 (And (Le (capacity Q f) (f 15)) (Le (capacity Q f) (f 17)))).
Lemma destination_rename Q f rho : rename_formula rho (destination Q f)=destination (rename_parameters rho Q) (fun i=>rename_term rho (f i)).
Proof. unfold destination;cbn [rename_formula].
 rewrite (model_rename (f 15) (f 16) (Succ (f 15)) rho).
 rewrite (ArithmeticNormalizedFacts.model_rename (f 17) (f 16) (Succ (f 15)) (f 18) (Succ (f 17)) rho).
 cbn [rename_term];rewrite !capacity_rename;reflexivity. Qed.
Definition inputs Q (f:nat->term):=And (conditions Q)
 (And (ArithmeticHereditaryNormalSyntax.normal Q (Succ (f 1)) (f 4))
 (And (ArithmeticHereditaryNormalSyntax.normal Q (f 1) (f 5))
 (And (ArithmeticHereditaryNormalSyntax.environment Q (f 0) (f 2))
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [f 0;f 1;f 2])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [Succ (f 0);Succ (f 1);ArithmeticRawInterchangeSyntax.lifted (f 3)])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvShift [f 2;f 3])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [f 1;f 5])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [Succ (f 1);f 4])
 (And (fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;f 5;f 4;f 6])
 (And (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.ReadN [f 1;f 6;f 11;f 7])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 12;Succ (f 0);ArithmeticRawInterchangeSyntax.lifted (f 3);f 4;f 8])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 13;f 0;f 2;f 5;f 9])
 (And (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 14;f 0;f 2;f 7;f 10])
 (destination Q f)))))))))))))).

Lemma inputs_rename Q f rho : rename_formula rho (inputs Q f)=inputs (rename_parameters rho Q) (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula];rewrite conditions_rename,
 !ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticHereditaryNormalSyntax.environment_rename,
 !ArithmeticHereditaryFacts.fact_rename,!fact_rename,ArithmeticNormalizedFacts.fact_rename,destination_rename;
 cbn [map rename_term];rewrite !ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition ready G Q f (HI:derives G (inputs Q f)) : derives G (conditions Q).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_normal G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryNormalSyntax.normal Q (Succ (f 1)) (f 4)).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_normal G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryNormalSyntax.normal Q (f 1) (f 5)).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_normal G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryNormalSyntax.environment Q (f 0) (f 2)).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_scope G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [f 0;f 1;f 2]).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition lifted_scope G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvScope [Succ (f 0);Succ (f 1);ArithmeticRawInterchangeSyntax.lifted (f 3)]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_shift G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.EnvShift [f 2;f 3]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_scope G Q f (HI:derives G (inputs Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [f 1;f 5]).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_scope G Q f (HI:derives G (inputs Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Scope [Succ (f 1);f 4]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_substitution G Q f (HI:derives G (inputs Q f)) : derives G (fact (syntax_table Q) (Succ (syntax_bound Q)) Substitute [Zero;f 5;f 4;f 6]).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_readback G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticNormalizedFacts.fact (normal_table Q) (Succ (normal_bound Q)) ArithmeticNormalizedProgram.ReadN [f 1;f 6;f 11;f 7]).
Proof. do 10 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_body G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 12;Succ (f 0);ArithmeticRawInterchangeSyntax.lifted (f 3);f 4;f 8]).
Proof. do 11 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_argument G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 13;f 0;f 2;f 5;f 9]).
Proof. do 12 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_type G Q f (HI:derives G (inputs Q f)) : derives G (ArithmeticHereditaryFacts.fact (worker_table Q) (Succ (worker_bound Q)) ArithmeticHereditaryProgram.Replace [f 14;f 0;f 2;f 7;f 10]).
Proof. do 13 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition destination_models G Q f (HI:derives G (inputs Q f)) : derives G (destination Q f).
Proof. do 14 apply and_right in HI;exact HI. Defined.
Definition lifted_normal G Q f (HI:derives G (inputs Q f)) :
 derives G (ArithmeticHereditaryNormalSyntax.environment Q (Succ (f 0)) (ArithmeticRawInterchangeSyntax.lifted (f 3))).
Proof.
 pose proof (ready G Q f HI) as MQ.
 eapply (ArithmeticNormalEnvironmentConstructors.lifted_normal G (syntax_bound Q) (normal_bound Q)
 (worker_bound Q) (entry_bound Q) (Add (worker_bound Q) (worker_bound Q))
 (syntax_table Q) (normal_table Q) (entry_table Q) (worker_table Q) (f 0) (f 2) (f 3)).
 - exact (original_model G Q MQ).
 - exact (normal_model G Q MQ).
 - exact (entry_model G Q MQ).
 - exact (worker_model G Q MQ).
 - exact (capacities G Q MQ).
 - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (worker_table Q) (Succ (worker_bound Q))
    (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [f 0;f 1;f 2] 0 (environment_scope G Q f HI)).
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound G (worker_table Q) (Succ (worker_bound Q))
    (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope)
    [Succ (f 0);Succ (f 1);ArithmeticRawInterchangeSyntax.lifted (f 3)] 2 (lifted_scope G Q f HI)).
 - exact (environment_normal G Q f HI).
 - exact (environment_shift G Q f HI).
Defined.
Definition paired G Q U I n E (HM:derives G (models Q U I))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.environment Q n E)) :
 derives G (ArithmeticEnvironmentReadbackProgram.fact I (Succ (env_size Q)) n E E (read_size Q)).
Proof.
 pose proof (and_right _ _ _ (and_right _ _ _ HM)) as HL.
 pose proof (all_elim G _ E HL) as HA.
 rewrite ArithmeticEnvironmentQuotationSyntax.property_inst in HA.
 exact (ArithmeticEnvironmentQuotationSyntax.use_at G
 (ArithmeticEnvironmentQuotationModels.instance (normal_bound Q) (syntax_table Q) (Succ (syntax_bound Q))
 (normal_table Q) (entry_bound Q) (entry_table Q) U I) E n HA HN).
Defined.
Definition with_quotes G Q f U I ct cu
 (HI:derives G (inputs Q f)) (HM:derives G (models Q U I))
 (HT:derives G (ArithmeticNormalizedFacts.fact U (Succ (read_size Q)) ArithmeticNormalizedProgram.ReadN [Succ (f 1);f 4;ct;f 4]))
 (HU:derives G (ArithmeticNormalizedFacts.fact U (Succ (read_size Q)) ArithmeticNormalizedProgram.ReadN [f 1;f 5;cu;f 5])) :
 derives G (output Q f).
Proof.
 pose proof (ready G Q f HI) as MQ.
 change (derives G (ArithmeticElementaryReadbackNaturality.output (instance Q f U I ct cu))).
 apply ArithmeticElementaryReadbackNaturality.construct.
 apply and_intro;[exact (original_model G Q MQ)|apply and_intro;[eapply and_left;exact HM|]].
 apply and_intro;[exact (worker_model G Q MQ)|apply and_intro;[exact (worker_model G Q MQ)|]].
 apply and_intro;[eapply and_left;eapply and_right;exact HM|].
 apply and_intro;[exact (environment_scope G Q f HI)|apply and_intro;[exact (lifted_scope G Q f HI)|]].
 apply and_intro;[exact (environment_shift G Q f HI)|].
 apply and_intro;[exact (argument_scope G Q f HI)|apply and_intro;[exact (body_scope G Q f HI)|]].
 apply and_intro;[exact (source_substitution G Q f HI)|apply and_intro;[exact HT|apply and_intro;[exact HU|]]].
 apply and_intro.
 - eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [apply read_cover|apply reflexive|exact (original_model G Q MQ)|exact (original_model G Q MQ)|
    exact (normal_model G Q MQ)|eapply and_left;exact HM|exact (source_readback G Q f HI)].
 - apply and_intro;[exact (replace_body G Q f HI)|apply and_intro;[exact (replace_argument G Q f HI)|]].
   apply and_intro;[exact (replace_type G Q f HI)|].
   apply and_intro;[exact (paired G Q U I (f 0) (f 2) HM (environment_normal G Q f HI))|].
   apply and_intro;[exact (paired G Q U I (Succ (f 0)) (ArithmeticRawInterchangeSyntax.lifted (f 3)) HM (lifted_normal G Q f HI))|].
   exact (destination_models G Q f HI).
Defined.
Definition after_body G Q f U I ct
 (HI:derives G (inputs Q f)) (HM:derives G (models Q U I))
 (HT:derives G (ArithmeticNormalizedFacts.fact U (Succ (read_size Q)) ArithmeticNormalizedProgram.ReadN [Succ (f 1);f 4;ct;f 4])) :
 derives G (output Q f).
Proof.
 pose proof (ready G Q f HI) as MQ.
 pose proof (ArithmeticNormalQuotation.quote_normal G true (normal_bound Q) (syntax_table Q)
 (Succ (syntax_bound Q)) (normal_table Q) (read_size Q) U (f 1) (f 5)
 (normal_model G Q MQ) (and_left _ _ _ HM) (reflexive G _) (argument_normal G Q f HI)) as EX.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S HT) as PT;rewrite ArithmeticNormalizedFacts.fact_rename in PT;
 cbn [map rename_term] in PT;rewrite read_size_rename in PT.
 unfold ArithmeticQuoteOutputSyntax.certificate in EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_quotes _ (rename_parameters Datatypes.S Q) (fun i=>shift_term (f i))
 (shift_term U) (shift_term I) (shift_term ct) (Var 0));[relax PI|relax PM|relax PT|].
 rewrite <-read_size_rename;eapply and_right;eapply and_right;apply here.
Defined.
Definition from_models G Q f U I (HI:derives G (inputs Q f)) (HM:derives G (models Q U I)) :
 derives G (output Q f).
Proof.
 pose proof (ready G Q f HI) as MQ.
 pose proof (ArithmeticNormalQuotation.quote_normal G true (normal_bound Q) (syntax_table Q)
 (Succ (syntax_bound Q)) (normal_table Q) (read_size Q) U (Succ (f 1)) (f 4)
 (normal_model G Q MQ) (and_left _ _ _ HM) (reflexive G _) (body_normal G Q f HI)) as EX.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite inputs_rename in PI.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite models_rename in PM.
 unfold ArithmeticQuoteOutputSyntax.certificate in EX;eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (after_body _ (rename_parameters Datatypes.S Q) (fun i=>shift_term (f i))
 (shift_term U) (shift_term I) (Var 0));[relax PI|relax PM|].
 rewrite <-read_size_rename;eapply and_right;eapply and_right;apply here.
Defined.
Definition construct G Q f (HI:derives G (inputs Q f)) : derives G (output Q f).
Proof.
 pose proof (ready G Q f HI) as MQ.
 pose proof (ArithmeticConstructedEnvironmentQuotation.construct G (normal_bound Q) (syntax_table Q)
 (Succ (syntax_bound Q)) (normal_table Q) (entry_bound Q) (entry_table Q)
 (normal_model G Q MQ) (entry_model G Q MQ)) as EX.
 pose proof (push 2 (ArithmeticEnvironmentQuotationModels.cap (normal_bound Q) (entry_bound Q)) G _ HI) as PI;
 unfold ArithmeticQuantifierBlocks.raise in PI;rewrite inputs_rename in PI.
 unfold ArithmeticEnvironmentQuotationModels.package in EX;
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact EX].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (from_models _ (up_parameters 2 Q) (fun i=>up 2 (f i)) (Var 1) (Var 0));[relax PI|apply here].
Defined.
Definition sentence Q:=ArithmeticQuantifierBlocks.alls 19
 (Imp (inputs (up_parameters 19 Q) (fun i=>Var (18-i))) (output (up_parameters 19 Q) (fun i=>Var (18-i)))).
Definition universal Q : derives [] (sentence Q).
Proof. unfold sentence;do 19 apply all_intro;apply imp_intro,construct,here. Defined.
Definition closed_sentence:=ArithmeticQuantifierBlocks.alls 27
 (let Q:=HereditaryNormalParameters (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) in
 Imp (inputs Q (fun i=>Var (18-i))) (output Q (fun i=>Var (18-i)))).
Definition closed : derives [] closed_sentence.
Proof. unfold closed_sentence;do 27 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticElementaryNormalTypeNaturality.
Print Assumptions ArithmeticElementaryNormalTypeNaturality.construct.
Print Assumptions ArithmeticElementaryNormalTypeNaturality.closed.
