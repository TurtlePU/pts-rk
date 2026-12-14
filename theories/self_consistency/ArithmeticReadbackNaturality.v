(** Compose the three actual hereditary replacements with their source
    readbacks into reordered original substitution and readback. Temporary
    raw outputs and helper models are constructed and eliminated in EA. *)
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
Module ArithmeticReadbackNaturality.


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
(** Actual source readbacks and three hereditary replacements imply the
 reordered ORIGINAL substitution/readback. Quotes of the normal body/argument
 and diagonal readbacks of the normal environment/lift are explicit inputs
 here; the next constructor supplies them. No reordered hereditary success.
 f: B,V,M,Y,D,R,T,S,A,I; n,k,E,F; t,u,s,C,t',u',C';
 body/argument/source certificates; body/argument/type ranks; two environment
 certificates; forward h,M,b,T,k,r and history g,U,d,V,p,w. *)
Definition initial B V Y:=ArithmeticJointReadbackReplacementInput.base B V Y.
Definition seed V Y D:=ArithmeticJointReadbackReplacementInput.seed V Y D.
Definition original B V M Y D:=ArithmeticJointReadbackExport.original (initial B V Y) V M (seed V Y D).
Lemma original_rename B V M Y D rho : rename_term rho (original B V M Y D)=
 original (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D).
Proof. unfold original,initial,seed;rewrite ArithmeticJointReadbackExport.original_rename,
 ArithmeticJointReadbackReplacementInput.base_rename,ArithmeticJointReadbackReplacementInput.seed_rename;reflexivity. Qed.
Definition normal B V M Y D:=ArithmeticJointReadbackExport.normal (initial B V Y) V M (seed V Y D).
Lemma normal_rename B V M Y D rho : rename_term rho (normal B V M Y D)=
 normal (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D).
Proof. unfold normal,initial,seed;rewrite ArithmeticJointReadbackExport.normal_rename,
 ArithmeticJointReadbackReplacementInput.base_rename,ArithmeticJointReadbackReplacementInput.seed_rename;reflexivity. Qed.
Definition raw B V M Y D:=ArithmeticJointReadbackExport.raw (initial B V Y) V M (seed V Y D).
Lemma raw_rename B V M Y D rho : rename_term rho (raw B V M Y D)=
 raw (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D).
Proof. unfold raw,initial,seed;rewrite ArithmeticJointReadbackExport.raw_rename,
 ArithmeticJointReadbackReplacementInput.base_rename,ArithmeticJointReadbackReplacementInput.seed_rename;reflexivity. Qed.
Definition bound V Y:=ArithmeticJointReadbackReplacementInput.output_bound V Y.
Lemma bound_rename V Y rho : rename_term rho (bound V Y)=bound (rename_term rho V) (rename_term rho Y).
Proof. apply ArithmeticJointReadbackReplacementInput.output_bound_rename. Qed.
Definition storage B V M Y D:=ArithmeticJointReadbackExport.storage (initial B V Y) V M (seed V Y D) (bound V Y).
Lemma storage_rename B V M Y D rho : rename_term rho (storage B V M Y D)=
 storage (rename_term rho B) (rename_term rho V) (rename_term rho M) (rename_term rho Y) (rename_term rho D).
Proof. unfold storage,initial,seed;rewrite ArithmeticJointReadbackExport.storage_rename,
 ArithmeticJointReadbackReplacementInput.base_rename,ArithmeticJointReadbackReplacementInput.seed_rename,bound_rename;reflexivity. Qed.
Definition package B V M Y D n E t v:=ArithmeticRawReadbackPackage.package
 (storage B V M Y D) (original B V M Y D) (normal B V M Y D) (raw B V M Y D)
 (bound V Y) n E t v.
Definition replacement G B V M Y D R T S A I r n k E t c Tn v d
 (HI:derives G (ArithmeticJointReadbackReplacementInput.input B V M Y D R T S A I true r n k E E t c Tn v d)) :
 derives G (package B V M Y D n E t v).
Proof.
 exact (ArithmeticJointReadbackExport.construct G (initial B V Y) V M (seed V Y D)
  (bound V Y) n E t v (ArithmeticJointReadbackUniformReplacement.construct G B V M Y D R T S A I true r n k E E t c Tn v d HI)).
Defined.
Definition instance (f:nat->term):nat->term:=fun i=>match i with
|0=>f 0
|1=>f 5
|2=>f 3
|3=>f 8
|4=>f 10
|5=>f 11
|6=>f 12
|7=>f 13
|8=>f 15
|9=>f 14
|10=>f 16
|11=>storage (f 0) (f 1) (f 2) (f 3) (f 4)
|12=>original (f 0) (f 1) (f 2) (f 3) (f 4)
|13=>normal (f 0) (f 1) (f 2) (f 3) (f 4)
|14=>raw (f 0) (f 1) (f 2) (f 3) (f 4)
|15=>bound (f 1) (f 3)
|16=>f 18
|17=>storage (f 0) (f 1) (f 2) (f 3) (f 4)
|18=>original (f 0) (f 1) (f 2) (f 3) (f 4)
|19=>normal (f 0) (f 1) (f 2) (f 3) (f 4)
|20=>raw (f 0) (f 1) (f 2) (f 3) (f 4)
|21=>bound (f 1) (f 3)
|22=>f 19
|23=>storage (f 0) (f 1) (f 2) (f 3) (f 4)
|24=>original (f 0) (f 1) (f 2) (f 3) (f 4)
|25=>normal (f 0) (f 1) (f 2) (f 3) (f 4)
|26=>raw (f 0) (f 1) (f 2) (f 3) (f 4)
|27=>bound (f 1) (f 3)
|28=>f 20
|29=>f 29
|30=>f 30
|31=>f 31
|32=>f 32
|33=>f 33
|34=>f 34
|35=>f 35
|36=>f 36
|37=>f 37
|38=>f 38
|39=>f 39
|40=>f 40
|_=>Zero end.
Lemma instance_rename f rho i : rename_term rho (instance f i)=instance (fun j=>rename_term rho (f j)) i.
Proof. unfold instance;do 41 (destruct i as [|i];[cbn beta iota;rewrite ?storage_rename,?original_rename,?normal_rename,?raw_rename,?bound_rename;reflexivity|]);reflexivity. Qed.
Definition target f:=ArithmeticReplacementReadbackSquare.target (instance f).
Definition output f:=ArithmeticReplacementReadbackSquare.output (instance f).
Lemma instance_ext f g (H:forall i,f i=g i) i : instance f i=instance g i.
Proof. unfold instance;rewrite !H;reflexivity. Qed.
Lemma target_ext f g (H:forall i,f i=g i) : target f=target g.
Proof. unfold target;apply ArithmeticReplacementReadbackSquare.target_ext;apply instance_ext,H. Qed.
Lemma output_ext f g (H:forall i,f i=g i) : output f=output g.
Proof. unfold output;apply ArithmeticReplacementReadbackSquare.output_ext;apply instance_ext,H. Qed.
Lemma target_rename f rho : rename_term rho (target f)=target (fun i=>rename_term rho (f i)).
Proof. unfold target;rewrite ArithmeticReplacementReadbackSquare.target_rename;
 apply ArithmeticReplacementReadbackSquare.target_ext;intro i;apply instance_rename. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. unfold output;rewrite ArithmeticReplacementReadbackSquare.output_rename;
 apply ArithmeticReplacementReadbackSquare.output_ext;intro i;apply instance_rename. Qed.
Definition inputs (f:nat->term):=And (model (f 0) (f 5) (Succ (f 0))) (And (ArithmeticNormalizedFacts.model (f 1) (f 5) (Succ (f 0)) (f 6) (Succ (f 1))) (And (ArithmeticHereditaryFacts.model (f 2) (f 5) (Succ (f 0)) (f 7) (Succ (f 2))) (And (ArithmeticHereditaryFacts.model (f 3) (f 5) (Succ (f 0)) (f 8) (Succ (f 3))) (And (ArithmeticEnvironmentReadbackProgram.model (f 4) (f 6) (Succ (f 1)) (f 9) (Succ (f 4))) (And (ArithmeticHereditaryFacts.fact (f 8) (Succ (f 3)) ArithmeticHereditaryProgram.EnvScope [f 10;f 11;f 12]) (And (ArithmeticHereditaryFacts.fact (f 8) (Succ (f 3)) ArithmeticHereditaryProgram.EnvScope [Succ (f 10);Succ (f 11);ArithmeticRawInterchangeSyntax.lifted (f 13)]) (And (ArithmeticHereditaryFacts.fact (f 8) (Succ (f 3)) ArithmeticHereditaryProgram.EnvShift [f 12;f 13]) (And (fact (f 5) (Succ (f 0)) Scope [f 11;f 15]) (And (fact (f 5) (Succ (f 0)) Scope [Succ (f 11);f 14]) (And (fact (f 5) (Succ (f 0)) Substitute [Zero;f 15;f 14;f 16]) (And (ArithmeticNormalizedFacts.fact (f 6) (Succ (f 1)) ArithmeticNormalizedProgram.ReadN [Succ (f 11);f 14;f 21;f 14]) (And (ArithmeticNormalizedFacts.fact (f 6) (Succ (f 1)) ArithmeticNormalizedProgram.ReadN [f 11;f 15;f 22;f 15]) (And (ArithmeticNormalizedFacts.fact (f 6) (Succ (f 1)) ArithmeticNormalizedProgram.ReadN [f 11;f 16;f 23;f 17]) (And (ArithmeticHereditaryFacts.fact (f 7) (Succ (f 2)) ArithmeticHereditaryProgram.Replace [f 24;Succ (f 10);ArithmeticRawInterchangeSyntax.lifted (f 13);f 14;f 18]) (And (ArithmeticHereditaryFacts.fact (f 7) (Succ (f 2)) ArithmeticHereditaryProgram.Replace [f 25;f 10;f 12;f 15;f 19]) (And (ArithmeticHereditaryFacts.fact (f 7) (Succ (f 2)) ArithmeticHereditaryProgram.Replace [f 26;f 10;f 12;f 17;f 20]) (And (ArithmeticEnvironmentReadbackProgram.fact (f 9) (Succ (f 4)) (f 10) (f 12) (f 12) (f 27)) (And (ArithmeticEnvironmentReadbackProgram.fact (f 9) (Succ (f 4)) (Succ (f 10)) (ArithmeticRawInterchangeSyntax.lifted (f 13)) (ArithmeticRawInterchangeSyntax.lifted (f 13)) (f 28)) (And (ArithmeticTowerSyntax.segment (f 29) (f 30) (f 31) (f 32)) (And (ArithmeticTowerSyntax.segment (f 35) (f 36) (f 37) (f 38)) (And (ArithmeticForwardReservoir.reservoir (f 29) (f 30) (f 31) (f 32) (target f) (f 33) (f 34) (normal (f 0) (f 1) (f 2) (f 3) (f 4))) (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height (f 35) (f 36) (f 37) (f 38) (ArithmeticHistoryStandardStart.start (f 30)) (f 39) (f 40) (normal (f 0) (f 1) (f 2) (f 3) (f 4)))))))))))))))))))))))).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun i=>rename_term rho (f i)).
Proof. unfold inputs;cbn [rename_formula];rewrite model_rename,ArithmeticNormalizedFacts.model_rename,
 !ArithmeticHereditaryFacts.model_rename,ArithmeticEnvironmentReadbackProgram.model_rename,
 !ArithmeticHereditaryFacts.fact_rename,!fact_rename,!ArithmeticNormalizedFacts.fact_rename,
 !ArithmeticEnvironmentReadbackProgram.fact_rename,!ArithmeticTowerRowSyntax.segment_rename,
 ArithmeticForwardReservoir.reservoir_rename,ArithmeticFixedTowerReserve.reservoir_rename,
 ArithmeticHistoryStandardStart.start_rename,target_rename,!normal_rename;
 cbn [map rename_term];rewrite !ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition original_model G f (HI:derives G (inputs f)) : derives G (model (f 0) (f 5) (Succ (f 0))).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition normal_model G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.model (f 1) (f 5) (Succ (f 0)) (f 6) (Succ (f 1))).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition worker_model G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.model (f 2) (f 5) (Succ (f 0)) (f 7) (Succ (f 2))).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_model G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.model (f 3) (f 5) (Succ (f 0)) (f 8) (Succ (f 3))).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition paired_model G f (HI:derives G (inputs f)) : derives G (ArithmeticEnvironmentReadbackProgram.model (f 4) (f 6) (Succ (f 1)) (f 9) (Succ (f 4))).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_scope G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 8) (Succ (f 3)) ArithmeticHereditaryProgram.EnvScope [f 10;f 11;f 12]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition lifted_scope G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 8) (Succ (f 3)) ArithmeticHereditaryProgram.EnvScope [Succ (f 10);Succ (f 11);ArithmeticRawInterchangeSyntax.lifted (f 13)]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_shift G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 8) (Succ (f 3)) ArithmeticHereditaryProgram.EnvShift [f 12;f 13]).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_scope G f (HI:derives G (inputs f)) : derives G (fact (f 5) (Succ (f 0)) Scope [f 11;f 15]).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_scope G f (HI:derives G (inputs f)) : derives G (fact (f 5) (Succ (f 0)) Scope [Succ (f 11);f 14]).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_substitution G f (HI:derives G (inputs f)) : derives G (fact (f 5) (Succ (f 0)) Substitute [Zero;f 15;f 14;f 16]).
Proof. do 10 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_quote G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.fact (f 6) (Succ (f 1)) ArithmeticNormalizedProgram.ReadN [Succ (f 11);f 14;f 21;f 14]).
Proof. do 11 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_quote G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.fact (f 6) (Succ (f 1)) ArithmeticNormalizedProgram.ReadN [f 11;f 15;f 22;f 15]).
Proof. do 12 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_readback G f (HI:derives G (inputs f)) : derives G (ArithmeticNormalizedFacts.fact (f 6) (Succ (f 1)) ArithmeticNormalizedProgram.ReadN [f 11;f 16;f 23;f 17]).
Proof. do 13 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_body G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 7) (Succ (f 2)) ArithmeticHereditaryProgram.Replace [f 24;Succ (f 10);ArithmeticRawInterchangeSyntax.lifted (f 13);f 14;f 18]).
Proof. do 14 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_argument G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 7) (Succ (f 2)) ArithmeticHereditaryProgram.Replace [f 25;f 10;f 12;f 15;f 19]).
Proof. do 15 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition replace_type G f (HI:derives G (inputs f)) : derives G (ArithmeticHereditaryFacts.fact (f 7) (Succ (f 2)) ArithmeticHereditaryProgram.Replace [f 26;f 10;f 12;f 17;f 20]).
Proof. do 16 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_reads G f (HI:derives G (inputs f)) : derives G (ArithmeticEnvironmentReadbackProgram.fact (f 9) (Succ (f 4)) (f 10) (f 12) (f 12) (f 27)).
Proof. do 17 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition lifted_reads G f (HI:derives G (inputs f)) : derives G (ArithmeticEnvironmentReadbackProgram.fact (f 9) (Succ (f 4)) (Succ (f 10)) (ArithmeticRawInterchangeSyntax.lifted (f 13)) (ArithmeticRawInterchangeSyntax.lifted (f 13)) (f 28)).
Proof. do 18 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_segment G f (HI:derives G (inputs f)) : derives G (ArithmeticTowerSyntax.segment (f 29) (f 30) (f 31) (f 32)).
Proof. do 19 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_segment G f (HI:derives G (inputs f)) : derives G (ArithmeticTowerSyntax.segment (f 35) (f 36) (f 37) (f 38)).
Proof. do 20 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_reserve G f (HI:derives G (inputs f)) : derives G (ArithmeticForwardReservoir.reservoir (f 29) (f 30) (f 31) (f 32) (target f) (f 33) (f 34) (normal (f 0) (f 1) (f 2) (f 3) (f 4))).
Proof. do 21 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_reserve G f (HI:derives G (inputs f)) : derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height (f 35) (f 36) (f 37) (f 38) (ArithmeticHistoryStandardStart.start (f 30)) (f 39) (f 40) (normal (f 0) (f 1) (f 2) (f 3) (f 4))).
Proof. do 22 apply and_right in HI;exact HI. Defined.
Definition body_package G f (HI:derives G (inputs f)) : derives G
 (ArithmeticReplacementReadbackSquare.body_package (instance f)).
Proof.
 apply (replacement G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
 (f 24) (Succ (f 10)) (Succ (f 11)) (ArithmeticRawInterchangeSyntax.lifted (f 13)) (f 14) (f 21) (f 14) (f 18) (f 28)).
 apply and_intro.
 - apply and_intro;[exact (original_model G f HI)|apply and_intro;[exact (normal_model G f HI)|]].
   apply and_intro;[exact (environment_model G f HI)|apply and_intro;
    [exact (lifted_scope G f HI)|exact (body_quote G f HI)]].
 - apply and_intro;[exact (worker_model G f HI)|apply and_intro;[exact (paired_model G f HI)|]].
   apply and_intro;[exact (lifted_scope G f HI)|apply and_intro;
    [exact (replace_body G f HI)|exact (lifted_reads G f HI)]].
Defined.
Definition argument_package G f (HI:derives G (inputs f)) : derives G
 (ArithmeticReplacementReadbackSquare.argument_package (instance f)).
Proof.
 apply (replacement G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
 (f 25) (f 10) (f 11) (f 12) (f 15) (f 22) (f 15) (f 19) (f 27)).
 apply and_intro.
 - apply and_intro;[exact (original_model G f HI)|apply and_intro;[exact (normal_model G f HI)|]].
   apply and_intro;[exact (environment_model G f HI)|apply and_intro;
    [exact (environment_scope G f HI)|exact (argument_quote G f HI)]].
 - apply and_intro;[exact (worker_model G f HI)|apply and_intro;[exact (paired_model G f HI)|]].
   apply and_intro;[exact (environment_scope G f HI)|apply and_intro;
    [exact (replace_argument G f HI)|exact (environment_reads G f HI)]].
Defined.
Definition contractum_package G f (HI:derives G (inputs f)) : derives G
 (ArithmeticReplacementReadbackSquare.contractum_package (instance f)).
Proof.
 apply (replacement G (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) (f 6) (f 7) (f 8) (f 9)
 (f 26) (f 10) (f 11) (f 12) (f 16) (f 23) (f 17) (f 20) (f 27)).
 apply and_intro.
 - apply and_intro;[exact (original_model G f HI)|apply and_intro;[exact (normal_model G f HI)|]].
   apply and_intro;[exact (environment_model G f HI)|apply and_intro;
    [exact (environment_scope G f HI)|exact (source_readback G f HI)]].
 - apply and_intro;[exact (worker_model G f HI)|apply and_intro;[exact (paired_model G f HI)|]].
   apply and_intro;[exact (environment_scope G f HI)|apply and_intro;
    [exact (replace_type G f HI)|exact (environment_reads G f HI)]].
Defined.
Definition construct G f (HI:derives G (inputs f)) : derives G (output f).
Proof. apply ArithmeticReplacementReadbackSquare.construct.
 - apply and_intro;[exact (original_model G f HI)|apply and_intro;[exact (environment_model G f HI)|]].
   apply and_intro;[exact (environment_scope G f HI)|apply and_intro;[exact (environment_shift G f HI)|]].
   apply and_intro;[exact (argument_scope G f HI)|apply and_intro;[exact (body_scope G f HI)|]].
   apply and_intro;[exact (source_substitution G f HI)|].
   apply and_intro;[exact (forward_segment G f HI)|apply and_intro;[exact (history_segment G f HI)|]].
   apply and_intro;[exact (forward_reserve G f HI)|exact (history_reserve G f HI)].
 - apply and_intro;[exact (body_package G f HI)|apply and_intro;
   [exact (argument_package G f HI)|exact (contractum_package G f HI)]].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 41
 (Imp (inputs (fun i=>Var (40-i))) (output (fun i=>Var (40-i)))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 41 apply all_intro;apply imp_intro,construct,here. Defined.
End ArithmeticReadbackNaturality.
Print Assumptions ArithmeticReadbackNaturality.construct.
Print Assumptions ArithmeticReadbackNaturality.universal.
