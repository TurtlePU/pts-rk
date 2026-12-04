(** Three actual raw replacement/readback results commute with original
    substitution. Construct common models, interchange and the forward
    readback; eliminate every temporary model and raw result witness. *)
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
Module ArithmeticReplacementReadbackSquare.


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
(** f: source original A,R; environment H,F; n,k,E,D,u,t,s;
 body K,B,V,Y,A,v; argument K,B,V,Y,A,v; contractum K,B,V,Y,A,v;
 forward h,M,b,T,k,r; history g,U,d,V,p,w.
 g: body R,T,J,x,c; argument R,T,J,x,c; contractum R,T,J,x,c.
 All data/model bounds are independent of existential table and code witnesses. *)
Definition base (f:nat->term):=Add (f 0) (Add (f 12) (Add (f 18) (f 24))).
Definition raw (f:nat->term):=Add (f 2) (Add (f 14) (Add (f 20) (f 26))).
Lemma base_rename f rho : rename_term rho (base f)=base (fun i=>rename_term rho (f i)).
Proof. reflexivity. Qed.
Lemma raw_rename f rho : rename_term rho (raw f)=raw (fun i=>rename_term rho (f i)).
Proof. reflexivity. Qed.
Definition base_0 G f : derives G (Le (f 0) (base f)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition base_1 G f : derives G (Le (f 12) (base f)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition base_2 G f : derives G (Le (f 18) (base f)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition base_3 G f : derives G (Le (f 24) (base f)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition raw_0 G f : derives G (Le (f 2) (raw f)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition raw_1 G f : derives G (Le (f 14) (raw f)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition raw_2 G f : derives G (Le (f 20) (raw f)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition raw_3 G f : derives G (Le (f 26) (raw f)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition interchange (f:nat->term) P F J W V (g:nat->term) : nat->term:=fun i=>match i with
 | 0=>base f
 | 1=>P
 | 2=>f 2
 | 3=>F
 | 4=>raw f
 | 5=>J
 | 6=>W
 | 7=>V
 | 8=>f 4
 | 9=>f 5
 | 10=>f 6
 | 11=>f 7
 | 12=>f 8
 | 13=>f 9
 | 14=>f 10
 | 15=>g 13
 | 16=>g 3
 | 17=>g 8
 | _=>Zero end.
Definition completion f:=ArithmeticUniformRawInterchange.limit
 (interchange f Zero Zero Zero Zero Zero (fun _=>Zero)).
Lemma completion_rename f rho : rename_term rho (completion f)=completion (fun i=>rename_term rho (f i)).
Proof. unfold completion;rewrite ArithmeticUniformRawInterchange.limit_rename;reflexivity. Qed.
Definition square (f:nat->term) V (g:nat->term) : nat->term:=fun i=>match i with
 | 0=>f 12
 | 1=>f 13
 | 2=>g 0
 | 3=>g 1
 | 4=>f 18
 | 5=>f 19
 | 6=>g 5
 | 7=>g 6
 | 8=>f 24
 | 9=>f 25
 | 10=>g 10
 | 11=>g 11
 | 12=>completion f
 | 13=>V
 | 14=>f 4
 | 15=>g 3
 | 16=>f 16
 | 17=>g 4
 | 18=>g 8
 | 19=>f 22
 | 20=>g 9
 | 21=>g 13
 | 22=>f 28
 | 23=>g 14
 | 24=>f 29
 | 25=>f 30
 | 26=>f 31
 | 27=>f 32
 | 28=>f 33
 | 29=>f 34
 | 30=>f 35
 | 31=>f 36
 | 32=>f 37
 | 33=>f 38
 | 34=>f 39
 | 35=>f 40
 | _=>Zero end.
Definition target f:=ArithmeticUniformSubstitutionReadback.target (square f Zero (fun _=>Zero)).
Definition output f:=ArithmeticUniformSubstitutionReadback.package (square f Zero (fun _=>Zero)).
Lemma target_ext f g (H:forall i,f i=g i) : target f=target g.
Proof. unfold target,square,completion,interchange,base,raw;rewrite !H;reflexivity. Qed.
Lemma output_ext f g (H:forall i,f i=g i) : output f=output g.
Proof. unfold output,square,completion,interchange,base,raw;rewrite !H;reflexivity. Qed.
Lemma target_rename f rho : rename_term rho (target f)=target (fun i=>rename_term rho (f i)).
Proof. unfold target;rewrite ArithmeticUniformSubstitutionReadback.target_rename;
 unfold ArithmeticUniformSubstitutionReadback.target,ArithmeticUniformSubstitutionReadback.source,square;
 cbn beta iota;rewrite completion_rename;reflexivity. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. unfold output;rewrite ArithmeticUniformSubstitutionReadback.package_rename;
 unfold ArithmeticUniformSubstitutionReadback.package,ArithmeticUniformSubstitutionReadback.point,
 ArithmeticUniformSubstitutionReadback.storage,ArithmeticUniformSubstitutionReadback.target,
 ArithmeticUniformSubstitutionReadback.source,square;cbn beta iota;
 rewrite completion_rename;reflexivity. Qed.
Definition points (f g:nat->term):=And (ArithmeticRawReadbackPackage.point (f 12) (f 13) (f 14) (f 15) (Succ (f 4)) (ArithmeticRawInterchangeSyntax.lifted (f 7)) (f 9) (f 16) (g 0) (g 1) (g 2) (g 3) (g 4)) (And (ArithmeticRawReadbackPackage.point (f 18) (f 19) (f 20) (f 21) (f 4) (f 6) (f 8) (f 22) (g 5) (g 6) (g 7) (g 8) (g 9)) (ArithmeticRawReadbackPackage.point (f 24) (f 25) (f 26) (f 27) (f 4) (f 6) (f 10) (f 28) (g 10) (g 11) (g 12) (g 13) (g 14))).
Lemma points_rename f g rho : rename_formula rho (points f g)=points (fun i=>rename_term rho (f i)) (fun i=>rename_term rho (g i)).
Proof. unfold points;cbn [rename_formula];rewrite !ArithmeticRawReadbackPackage.point_rename;
 cbn [rename_term];rewrite ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition data (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0))) (And (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))) (And (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvScope [f 4;f 5;f 6]) (And (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvShift [f 6;f 7]) (And (fact (f 1) (Succ (f 0)) Scope [f 5;f 8]) (And (fact (f 1) (Succ (f 0)) Scope [Succ (f 5);f 9]) (And (fact (f 1) (Succ (f 0)) Substitute [Zero;f 8;f 9;f 10]) (And (ArithmeticTowerSyntax.segment (f 29) (f 30) (f 31) (f 32)) (And (ArithmeticTowerSyntax.segment (f 35) (f 36) (f 37) (f 38)) (And (ArithmeticForwardReservoir.reservoir (f 29) (f 30) (f 31) (f 32) (target f) (f 33) (f 34) (f 25)) (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height (f 35) (f 36) (f 37) (f 38) (ArithmeticHistoryStandardStart.start (f 30)) (f 39) (f 40) (f 25))))))))))).
Lemma data_rename f rho : rename_formula rho (data f)=data (fun i=>rename_term rho (f i)).
Proof. unfold data;cbn [rename_formula];rewrite model_rename,ArithmeticHereditaryFacts.model_rename,
 !ArithmeticHereditaryFacts.fact_rename,!fact_rename,!ArithmeticTowerRowSyntax.segment_rename,
 ArithmeticForwardReservoir.reservoir_rename,ArithmeticFixedTowerReserve.reservoir_rename,
 ArithmeticHistoryStandardStart.start_rename,target_rename;reflexivity. Qed.
Definition original G f (HI:derives G (data f)) : derives G (model (f 0) (f 1) (Succ (f 0))).
Proof. do 0 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment G f (HI:derives G (data f)) : derives G (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2))).
Proof. do 1 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_scope G f (HI:derives G (data f)) : derives G (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvScope [f 4;f 5;f 6]).
Proof. do 2 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition environment_shift G f (HI:derives G (data f)) : derives G (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvShift [f 6;f 7]).
Proof. do 3 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition argument_scope G f (HI:derives G (data f)) : derives G (fact (f 1) (Succ (f 0)) Scope [f 5;f 8]).
Proof. do 4 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition body_scope G f (HI:derives G (data f)) : derives G (fact (f 1) (Succ (f 0)) Scope [Succ (f 5);f 9]).
Proof. do 5 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition source_substitution G f (HI:derives G (data f)) : derives G (fact (f 1) (Succ (f 0)) Substitute [Zero;f 8;f 9;f 10]).
Proof. do 6 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_segment G f (HI:derives G (data f)) : derives G (ArithmeticTowerSyntax.segment (f 29) (f 30) (f 31) (f 32)).
Proof. do 7 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_segment G f (HI:derives G (data f)) : derives G (ArithmeticTowerSyntax.segment (f 35) (f 36) (f 37) (f 38)).
Proof. do 8 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition forward_reserve G f (HI:derives G (data f)) : derives G (ArithmeticForwardReservoir.reservoir (f 29) (f 30) (f 31) (f 32) (target f) (f 33) (f 34) (f 25)).
Proof. do 9 apply and_right in HI;exact (and_left _ _ _ HI). Defined.
Definition history_reserve G f (HI:derives G (data f)) : derives G (ArithmeticFixedTowerReserve.reservoir ArithmeticHistoryStandardBounds.fixed_height (f 35) (f 36) (f 37) (f 38) (ArithmeticHistoryStandardStart.start (f 30)) (f 39) (f 40) (f 25)).
Proof. do 10 apply and_right in HI;exact HI. Defined.
Definition body G f g (HP:derives G (points f g)) : derives G (ArithmeticRawReadbackPackage.point (f 12) (f 13) (f 14) (f 15) (Succ (f 4)) (ArithmeticRawInterchangeSyntax.lifted (f 7)) (f 9) (f 16) (g 0) (g 1) (g 2) (g 3) (g 4)).
Proof. do 0 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition argument G f g (HP:derives G (points f g)) : derives G (ArithmeticRawReadbackPackage.point (f 18) (f 19) (f 20) (f 21) (f 4) (f 6) (f 8) (f 22) (g 5) (g 6) (g 7) (g 8) (g 9)).
Proof. do 1 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition contractum G f g (HP:derives G (points f g)) : derives G (ArithmeticRawReadbackPackage.point (f 24) (f 25) (f 26) (f 27) (f 4) (f 6) (f 10) (f 28) (g 10) (g 11) (g 12) (g 13) (g 14)).
Proof. do 2 apply and_right in HP;exact HP. Defined.
Definition with_models G f g P F J V
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2))))
 (MJ:derives G (ArithmeticRawReplacementProgram.model (raw f) P (Succ (base f)) J (Succ (raw f))))
 (MV:derives G (model (completion f) V (Succ (completion f)))) : derives G (output f).
Proof.
 pose proof (body G f g HP) as HB.
 pose proof (argument G f g HP) as HA.
 pose proof (contractum G f g HP) as HC.
 pose proof (original G f HI) as MR.
 pose proof (environment G f HI) as MH.
 assert (SUB:derives G (ArithmeticUniformRawInterchange.output (interchange f P F J (completion f) V g))).
 { apply ArithmeticUniformRawInterchange.construct.
   apply and_intro;[exact MP|apply and_intro;[exact MF|apply and_intro;[exact MJ|]]].
   apply and_intro;[exact (ArithmeticHereditaryCarrier.two_model_fact G (f 2) (f 2) (f 0) (base f) (f 1) P (f 3) F
    ArithmeticHereditaryProgram.EnvScope [f 4;f 5;f 6] (reflexive G _) (base_0 G f) MR MP MH MF (environment_scope G f HI))|].
   apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[apply base_0|exact MR|exact MP|exact (argument_scope G f HI)]|].
   apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[apply base_0|exact MR|exact MP|exact (body_scope G f HI)]|].
   apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[apply base_0|exact MR|exact MP|exact (source_substitution G f HI)]|].
   apply and_intro;[exact (ArithmeticSharedEnvironmentCarrier.map_to_raw G (f 2) (raw f) (f 0) (base f) (f 1) P (f 3) J
    (f 6) (f 7) (raw_0 G f) (base_0 G f) MR MP MH MJ (environment_shift G f HI))|].
   apply and_intro;[eapply ArithmeticRawReplacementCarrier.two_model_fact;
    [apply raw_3|apply base_3|eapply and_left;exact HC|exact MP|
     eapply and_left;do 2 eapply and_right;exact HC|exact MJ|eapply and_left;do 4 eapply and_right;exact HC]|].
   apply and_intro;[eapply ArithmeticRawReplacementCarrier.two_model_fact;
    [apply raw_1|apply base_1|eapply and_left;exact HB|exact MP|
     eapply and_left;do 2 eapply and_right;exact HB|exact MJ|eapply and_left;do 4 eapply and_right;exact HB]|].
   apply and_intro;[eapply ArithmeticRawReplacementCarrier.two_model_fact;
    [apply raw_2|apply base_2|eapply and_left;exact HA|exact MP|
     eapply and_left;do 2 eapply and_right;exact HA|exact MJ|eapply and_left;do 4 eapply and_right;exact HA]|].
   apply and_intro;[exact MV|apply reflexive]. }
 change (derives G (ArithmeticUniformSubstitutionReadback.package (square f V g))).
 apply ArithmeticUniformSubstitutionReadback.construct.
 apply and_intro;[apply and_intro;[eapply and_left;exact HB|apply and_intro;
  [eapply and_left;eapply and_right;exact HB|do 6 apply and_right in HB;exact HB]]|].
 apply and_intro;[apply and_intro;[eapply and_left;exact HA|apply and_intro;
  [eapply and_left;eapply and_right;exact HA|do 6 apply and_right in HA;exact HA]]|].
 apply and_intro;[apply and_intro;[eapply and_left;exact HC|apply and_intro;
  [eapply and_left;eapply and_right;exact HC|do 6 apply and_right in HC;exact HC]]|].
 apply and_intro;[exact MV|apply and_intro;[exact SUB|]].
 apply and_intro;[exact (forward_segment G f HI)|apply and_intro;[exact (history_segment G f HI)|]].
 assert (BC:derives G (Le (g 14) (f 25))).
 { apply ArithmeticDiscreteOrder.reflects;do 6 apply and_right in HC;
   exact (field_bound G (g 11) (Succ (f 25)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
    [f 4;g 13;g 14;f 28] 2 HC). }
 apply and_intro.
 - exact (ArithmeticReadbackForwardAdapter.lower_count G ArithmeticForwardTransitionBounds.fixed_height
   (f 29) (f 30) (f 31) (f 32) (target f) (f 33) (f 34) (f 25) (g 14) BC (forward_reserve G f HI)).
 - exact (ArithmeticReadbackForwardAdapter.lower_count G ArithmeticHistoryStandardBounds.fixed_height
   (f 35) (f 36) (f 37) (f 38) (ArithmeticHistoryStandardStart.start (f 30)) (f 39) (f 40)
   (f 25) (g 14) BC (history_reserve G f HI)).
Defined.
Definition with_raw G f g P F J
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2))))
 (MJ:derives G (ArithmeticRawReplacementProgram.model (raw f) P (Succ (base f)) J (Succ (raw f))))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite model_rename in PMP;cbn [rename_term] in PMP;rewrite !base_rename in PMP.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticHereditaryFacts.model_rename in PMF;cbn [rename_term] in PMF;rewrite !base_rename in PMF.
 pose proof (renaming _ _ Datatypes.S MJ) as PMJ;rewrite ArithmeticRawReplacementProgram.model_rename in PMJ;cbn [rename_term] in PMJ;rewrite !raw_rename,!base_rename in PMJ.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (completion f) (Succ (completion f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_models _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term P) (shift_term F) (shift_term J) (Var 0));
 [apply under;exact PI|apply under;exact PP|apply under;exact PMP|apply under;exact PMF|apply under;exact PMJ|eapply and_right;apply here].
Defined.
Definition with_environment G f g P F
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 (MF:derives G (ArithmeticHereditaryFacts.model (f 2) P (Succ (base f)) F (Succ (f 2))))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite model_rename in PMP;cbn [rename_term] in PMP;rewrite !base_rename in PMP.
 pose proof (renaming _ _ Datatypes.S MF) as PMF;rewrite ArithmeticHereditaryFacts.model_rename in PMF;cbn [rename_term] in PMF;rewrite !base_rename in PMF.
 pose proof (ArithmeticRawReplacementProgram.exists_model G (raw f) P (Succ (base f)) (Succ (raw f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_raw _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term P) (shift_term F) (Var 0));
 [apply under;exact PI|apply under;exact PP|apply under;exact PMP|apply under;exact PMF|eapply and_right;apply here].
Defined.
Definition with_base G f g P
 (HI:derives G (data f)) (HP:derives G (points f g))
 (MP:derives G (model (base f) P (Succ (base f))))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (renaming _ _ Datatypes.S MP) as PMP;rewrite model_rename in PMP;cbn [rename_term] in PMP;rewrite !base_rename in PMP.
 pose proof (ArithmeticHereditaryFacts.exists_model G (f 2) P (Succ (base f)) (Succ (f 2))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_environment _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (shift_term P) (Var 0));
 [apply under;exact PI|apply under;exact PP|apply under;exact PMP|eapply and_right;apply here].
Defined.
Definition from_points G f g
 (HI:derives G (data f)) (HP:derives G (points f g))
 : derives G (output f).
Proof.
 pose proof (renaming _ _ Datatypes.S HI) as PI;rewrite data_rename in PI.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite points_rename in PP.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (base f) (Succ (base f))) as EX.
 unfold BEx,shift_term in EX;cbn [rename_term] in EX;
 rewrite ?completion_rename,?base_rename,?raw_rename in EX.
 eapply ex_elim;[exact EX|].
 unfold shift_formula;rewrite output_rename.
 eapply (with_base _ (fun i=>shift_term (f i)) (fun i=>shift_term (g i)) (Var 0));
 [apply under;exact PI|apply under;exact PP|eapply and_right;apply here].
Defined.
Definition body_point (f g:nat->term):=ArithmeticRawReadbackPackage.point (f 12) (f 13) (f 14) (f 15) (Succ (f 4)) (ArithmeticRawInterchangeSyntax.lifted (f 7)) (f 9) (f 16) (g 0) (g 1) (g 2) (g 3) (g 4).
Definition body_package (f:nat->term):=ArithmeticRawReadbackPackage.package (f 11) (f 12) (f 13) (f 14) (f 15) (Succ (f 4)) (ArithmeticRawInterchangeSyntax.lifted (f 7)) (f 9) (f 16).
Lemma body_point_rename f g rho : rename_formula rho (body_point f g)=
 body_point (fun i=>rename_term rho (f i)) (fun i=>rename_term rho (g i)).
Proof. unfold body_point;rewrite ArithmeticRawReadbackPackage.point_rename;
 cbn [rename_term];rewrite ?ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Lemma body_package_rename f rho : rename_formula rho (body_package f)=
 body_package (fun i=>rename_term rho (f i)).
Proof. unfold body_package;rewrite ArithmeticRawReadbackPackage.package_rename;
 cbn [rename_term];rewrite ?ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition argument_point (f g:nat->term):=ArithmeticRawReadbackPackage.point (f 18) (f 19) (f 20) (f 21) (f 4) (f 6) (f 8) (f 22) (g 0) (g 1) (g 2) (g 3) (g 4).
Definition argument_package (f:nat->term):=ArithmeticRawReadbackPackage.package (f 17) (f 18) (f 19) (f 20) (f 21) (f 4) (f 6) (f 8) (f 22).
Lemma argument_point_rename f g rho : rename_formula rho (argument_point f g)=
 argument_point (fun i=>rename_term rho (f i)) (fun i=>rename_term rho (g i)).
Proof. unfold argument_point;rewrite ArithmeticRawReadbackPackage.point_rename;
 cbn [rename_term];rewrite ?ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Lemma argument_package_rename f rho : rename_formula rho (argument_package f)=
 argument_package (fun i=>rename_term rho (f i)).
Proof. unfold argument_package;rewrite ArithmeticRawReadbackPackage.package_rename;
 cbn [rename_term];rewrite ?ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition contractum_point (f g:nat->term):=ArithmeticRawReadbackPackage.point (f 24) (f 25) (f 26) (f 27) (f 4) (f 6) (f 10) (f 28) (g 0) (g 1) (g 2) (g 3) (g 4).
Definition contractum_package (f:nat->term):=ArithmeticRawReadbackPackage.package (f 23) (f 24) (f 25) (f 26) (f 27) (f 4) (f 6) (f 10) (f 28).
Lemma contractum_point_rename f g rho : rename_formula rho (contractum_point f g)=
 contractum_point (fun i=>rename_term rho (f i)) (fun i=>rename_term rho (g i)).
Proof. unfold contractum_point;rewrite ArithmeticRawReadbackPackage.point_rename;
 cbn [rename_term];rewrite ?ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Lemma contractum_package_rename f rho : rename_formula rho (contractum_package f)=
 contractum_package (fun i=>rename_term rho (f i)).
Proof. unfold contractum_package;rewrite ArithmeticRawReadbackPackage.package_rename;
 cbn [rename_term];rewrite ?ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.
Definition packages (f:nat->term):=And (body_package f) (And (argument_package f) (contractum_package f)).
Lemma packages_rename f rho : rename_formula rho (packages f)=packages (fun i=>rename_term rho (f i)).
Proof. unfold packages;cbn [rename_formula];rewrite body_package_rename,argument_package_rename,contractum_package_rename;reflexivity. Qed.
Definition join (b a c:nat->term) : nat->term:=fun i=>match i with
 | 0=>b 0|1=>b 1|2=>b 2|3=>b 3|4=>b 4
 | 5=>a 0|6=>a 1|7=>a 2|8=>a 3|9=>a 4
 | 10=>c 0|11=>c 1|12=>c 2|13=>c 3|14=>c 4|_=>Zero end.
Definition after_argument G f b a (HI:derives G (data f))
 (HB:derives G (body_point f b)) (HA:derives G (argument_point f a))
 (HC:derives G (contractum_package f)) : derives G (output f).
Proof.
 pose proof (push 5 (f 23) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite data_rename in PI.
 pose proof (push 5 (f 23) G _ HB) as PB;unfold ArithmeticQuantifierBlocks.raise in PB;rewrite body_point_rename in PB.
 pose proof (push 5 (f 23) G _ HA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite argument_point_rename in PA.
 unfold contractum_package,ArithmeticRawReadbackPackage.package in HC.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HC].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (from_points _ (fun i=>up 5 (f i))
 (join (fun i=>up 5 (b i)) (fun i=>up 5 (a i)) (fun i=>Var (4-i))));[relax PI|].
 apply and_intro;[relax PB|apply and_intro;[relax PA|apply here]].
Defined.
Definition after_body G f b (HI:derives G (data f))
 (HB:derives G (body_point f b)) (HA:derives G (argument_package f))
 (HC:derives G (contractum_package f)) : derives G (output f).
Proof.
 pose proof (push 5 (f 17) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite data_rename in PI.
 pose proof (push 5 (f 17) G _ HB) as PB;unfold ArithmeticQuantifierBlocks.raise in PB;rewrite body_point_rename in PB.
 pose proof (push 5 (f 17) G _ HC) as PC;unfold ArithmeticQuantifierBlocks.raise in PC;rewrite contractum_package_rename in PC.
 unfold argument_package,ArithmeticRawReadbackPackage.package in HA.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HA].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (after_argument _ (fun i=>up 5 (f i)) (fun i=>up 5 (b i)) (fun i=>Var (4-i)));
 [relax PI|relax PB|apply here|relax PC].
Defined.
Definition construct G f (HI:derives G (data f)) (HP:derives G (packages f)) : derives G (output f).
Proof.
 pose proof (and_left _ _ _ HP) as HB.
 pose proof (and_left _ _ _ (and_right _ _ _ HP)) as HA.
 pose proof (and_right _ _ _ (and_right _ _ _ HP)) as HC.
 pose proof (push 5 (f 11) G _ HI) as PI;unfold ArithmeticQuantifierBlocks.raise in PI;rewrite data_rename in PI.
 pose proof (push 5 (f 11) G _ HA) as PA;unfold ArithmeticQuantifierBlocks.raise in PA;rewrite argument_package_rename in PA.
 pose proof (push 5 (f 11) G _ HC) as PC;unfold ArithmeticQuantifierBlocks.raise in PC;rewrite contractum_package_rename in PC.
 unfold body_package,ArithmeticRawReadbackPackage.package in HB.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HB].
 unfold ArithmeticQuantifierBlocks.raise;rewrite output_rename.
 eapply (after_body _ (fun i=>up 5 (f i)) (fun i=>Var (4-i)));
 [relax PI| |relax PA|relax PC].
 unfold body_point,up;cbn [rename_term];rewrite <-ArithmeticRawInterchangeSyntax.lifted_rename;apply here.
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 41
 (Imp (data (fun i=>Var (40-i))) (Imp (packages (fun i=>Var (40-i))) (output (fun i=>Var (40-i))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 41 apply all_intro;do 2 apply imp_intro;eapply construct;[apply under,here|apply here]. Defined.
End ArithmeticReplacementReadbackSquare.
Print Assumptions ArithmeticReplacementReadbackSquare.construct.
Print Assumptions ArithmeticReplacementReadbackSquare.universal.
