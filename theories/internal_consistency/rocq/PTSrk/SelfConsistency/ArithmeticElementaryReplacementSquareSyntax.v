(** Raw replacement packages with elementary substitution/readback destination guards. *)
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
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionReadbackSyntax ArithmeticElementarySubstitutionReadback ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementaryForwardCapacity.
Module ArithmeticElementaryReplacementSquareSyntax.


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
 | _=>Zero end.

Lemma completion_ext f g (H:forall i,f i=g i) : completion f=completion g.
Proof. unfold completion,interchange,base,raw;rewrite !H;reflexivity. Qed.
Lemma square_rename f V g rho i : rename_term rho (square f V g i)=
 square (fun z=>rename_term rho (f z)) (rename_term rho V) (fun z=>rename_term rho (g z)) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]];cbn [square];rewrite ?completion_rename;reflexivity. Qed.
Lemma square_ext f g V h (H:forall i,f i=g i) i : square f V h i=square g V h i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]]]]]]]]]]]]];cbn [square];try reflexivity;try apply H;apply completion_ext;exact H. Qed.
Lemma uniform_package_ext f g (H:forall i,f i=g i) :
 ArithmeticElementarySubstitutionReadbackSyntax.package f=ArithmeticElementarySubstitutionReadbackSyntax.package g.
Proof.
 unfold ArithmeticElementarySubstitutionReadbackSyntax.package,BEx,ArithmeticElementarySubstitutionReadbackSyntax.storage.
 rewrite (ArithmeticElementarySubstitutionReadbackSyntax.target_ext f g H).
 f_equal;f_equal;apply ArithmeticElementarySubstitutionReadbackSyntax.point_ext;intro z;rewrite (H z);reflexivity.
Qed.
Definition target f:=ArithmeticElementarySubstitutionReadbackSyntax.target (square f Zero (fun _=>Zero)).
Definition output f:=ArithmeticElementarySubstitutionReadbackSyntax.package (square f Zero (fun _=>Zero)).
Lemma target_ext f g (H:forall i,f i=g i) : target f=target g.
Proof. apply ArithmeticElementarySubstitutionReadbackSyntax.target_ext;intro i;apply square_ext;exact H. Qed.
Lemma output_ext f g (H:forall i,f i=g i) : output f=output g.
Proof. apply uniform_package_ext;intro i;apply square_ext;exact H. Qed.
Lemma target_rename f rho : rename_term rho (target f)=target (fun i=>rename_term rho (f i)).
Proof. unfold target;rewrite ArithmeticElementarySubstitutionReadbackSyntax.target_rename.
 apply ArithmeticElementarySubstitutionReadbackSyntax.target_ext;intro i;apply square_rename. Qed.
Lemma output_rename f rho : rename_formula rho (output f)=output (fun i=>rename_term rho (f i)).
Proof. unfold output;rewrite ArithmeticElementarySubstitutionReadbackSyntax.package_rename.
 apply uniform_package_ext;intro i;apply square_rename. Qed.
Lemma output_instance f V g : output f=ArithmeticElementarySubstitutionReadbackSyntax.package (square f V g).
Proof. reflexivity. Qed.
Definition bound (f:nat->term):=ArithmeticElementaryForwardCapacity.limit (Add (target f) (f 25)).
Lemma bound_rename f rho : rename_term rho (bound f)=bound (fun i=>rename_term rho (f i)).
Proof. unfold bound;rewrite ArithmeticElementaryForwardCapacity.limit_rename;cbn [rename_term];rewrite target_rename;reflexivity. Qed.
Definition destination (f:nat->term):=And (model (f 29) (f 30) (Succ (f 29)))
 (And (ArithmeticNormalizedFacts.model (f 31) (f 30) (Succ (f 29)) (f 32) (Succ (f 31)))
 (And (Le (bound f) (f 29)) (Le (bound f) (f 31)))).
Lemma destination_rename f rho : rename_formula rho (destination f)=destination (fun i=>rename_term rho (f i)).
Proof. unfold destination;cbn [rename_formula].
 rewrite (model_rename (f 29) (f 30) (Succ (f 29)) rho).
 rewrite (ArithmeticNormalizedFacts.model_rename (f 31) (f 30) (Succ (f 29)) (f 32) (Succ (f 31)) rho).
 cbn [rename_term];rewrite !bound_rename;reflexivity. Qed.
Definition points (f g:nat->term):=And (ArithmeticRawReadbackPackage.point (f 12) (f 13) (f 14) (f 15) (Succ (f 4)) (ArithmeticRawInterchangeSyntax.lifted (f 7)) (f 9) (f 16) (g 0) (g 1) (g 2) (g 3) (g 4)) (And (ArithmeticRawReadbackPackage.point (f 18) (f 19) (f 20) (f 21) (f 4) (f 6) (f 8) (f 22) (g 5) (g 6) (g 7) (g 8) (g 9)) (ArithmeticRawReadbackPackage.point (f 24) (f 25) (f 26) (f 27) (f 4) (f 6) (f 10) (f 28) (g 10) (g 11) (g 12) (g 13) (g 14))).
Lemma points_rename f g rho : rename_formula rho (points f g)=points (fun i=>rename_term rho (f i)) (fun i=>rename_term rho (g i)).
Proof. unfold points;cbn [rename_formula];rewrite !ArithmeticRawReadbackPackage.point_rename;
 cbn [rename_term];rewrite ArithmeticRawInterchangeSyntax.lifted_rename;reflexivity. Qed.

Definition data (f:nat->term):=And (model (f 0) (f 1) (Succ (f 0)))
 (And (ArithmeticHereditaryFacts.model (f 2) (f 1) (Succ (f 0)) (f 3) (Succ (f 2)))
 (And (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvScope [f 4;f 5;f 6])
 (And (ArithmeticHereditaryFacts.fact (f 3) (Succ (f 2)) ArithmeticHereditaryProgram.EnvShift [f 6;f 7])
 (And (fact (f 1) (Succ (f 0)) Scope [f 5;f 8])
 (And (fact (f 1) (Succ (f 0)) Scope [Succ (f 5);f 9])
 (And (fact (f 1) (Succ (f 0)) Substitute [Zero;f 8;f 9;f 10]) (destination f))))))).
Lemma data_rename f rho : rename_formula rho (data f)=data (fun i=>rename_term rho (f i)).
Proof. unfold data;cbn [rename_formula];rewrite model_rename,ArithmeticHereditaryFacts.model_rename,
 ArithmeticHereditaryFacts.fact_rename,ArithmeticHereditaryFacts.fact_rename,
 fact_rename,fact_rename,fact_rename,destination_rename;reflexivity. Qed.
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
Definition destination_models G f (HI:derives G (data f)) : derives G (destination f).
Proof. do 7 eapply and_right;exact HI. Defined.
Definition body G f g (HP:derives G (points f g)) : derives G (ArithmeticRawReadbackPackage.point (f 12) (f 13) (f 14) (f 15) (Succ (f 4)) (ArithmeticRawInterchangeSyntax.lifted (f 7)) (f 9) (f 16) (g 0) (g 1) (g 2) (g 3) (g 4)).
Proof. do 0 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition argument G f g (HP:derives G (points f g)) : derives G (ArithmeticRawReadbackPackage.point (f 18) (f 19) (f 20) (f 21) (f 4) (f 6) (f 8) (f 22) (g 5) (g 6) (g 7) (g 8) (g 9)).
Proof. do 1 apply and_right in HP;exact (and_left _ _ _ HP). Defined.
Definition contractum G f g (HP:derives G (points f g)) : derives G (ArithmeticRawReadbackPackage.point (f 24) (f 25) (f 26) (f 27) (f 4) (f 6) (f 10) (f 28) (g 10) (g 11) (g 12) (g 13) (g 14)).
Proof. do 2 apply and_right in HP;exact HP. Defined.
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
End ArithmeticElementaryReplacementSquareSyntax.
