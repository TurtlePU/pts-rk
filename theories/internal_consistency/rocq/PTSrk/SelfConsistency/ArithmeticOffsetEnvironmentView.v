(** Accepted offset maps expose their tail map and the actual auxiliary offset fact of the newest entry; empty maps preserve emptiness. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticCallSyntax ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticWitnessAssignments
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
  ArithmeticOffsetEnvironmentProgram.
Module ArithmeticOffsetEnvironmentView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticOffsetEnvironmentProgram.ArithmeticOffsetEnvironmentProgram.
Definition point R d T h k E a F X u:=And (Eq F (binary GExtend X u))
 (And (ArithmeticOffsetEnvironmentProgram.fact T h k E X) (ArithmeticCheckerFacts.fact R d Shift [Zero;k;a;u])).
Definition result W R d T k E a F:=exists_block 2 W
 (point (up 2 R) (up 2 d) (up 2 T) (Succ (up 2 W)) (up 2 k) (up 2 E) (up 2 a) (up 2 F) (Var 1) (Var 0)).
Lemma point_bounded R d T h k E a F X u : bounded (point R d T h k E a F X u).
Proof. apply bounded_and;[constructor|apply bounded_and;apply ArithmeticCheckerFacts.fact_bounded]. Qed.
Lemma result_bounded W R d T k E a F : bounded (result W R d T k E a F).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,point_bounded. Qed.
Lemma point_rename R d T h k E a F X u f : rename_formula f (point R d T h k E a F X u)=
 point (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f h) (rename_term f k) (rename_term f E) (rename_term f a) (rename_term f F) (rename_term f X) (rename_term f u).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,ArithmeticOffsetEnvironmentProgram.fact_rename,ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_subst R d T h k E a F X u s : subst_formula s (point R d T h k E a F X u)=
 point (subst_term s R) (subst_term s d) (subst_term s T) (subst_term s h) (subst_term s k) (subst_term s E) (subst_term s a) (subst_term s F) (subst_term s X) (subst_term s u).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticOffsetEnvironmentProgram.fact_subst,ArithmeticCheckerFacts.fact_subst;reflexivity. Qed.
Lemma result_rename W R d T k E a F f : rename_formula f (result W R d T k E a F)=
 result (rename_term f W) (rename_term f R) (rename_term f d) (rename_term f T) (rename_term f k) (rename_term f E) (rename_term f a) (rename_term f F).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G W R d T k E a F X u (HX:derives G (Le X W)) (HU:derives G (Le u W))
 (HE:derives G (Eq F (binary GExtend X u))) (HP:derives G (fact T (Succ W) k E X))
 (HS:derives G (ArithmeticCheckerFacts.fact R d Shift [Zero;k;a;u])) : derives G (result W R d T k E a F).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>u|_=>X end)).
 - intros [|[|z]] Hz;try lia;assumption.
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition empty_rejects_extension G W R d T k E a F :
 branch empty_rule G W R d T (Succ W) (query k (binary GExtend E a) F) (result W R d T k E a F).
Proof.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>pose proof (argument C empty_rule R d T (Succ W) Context
  [Var 0;atom GEmpty;atom GEmpty] [k;binary GExtend E a;F] 1 eq_refl (here _ _)) as HE end.
 cbn [nth] in HE;unfold binary,up in HE;rewrite unary_rename in HE.
 eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|apply symmetry;exact HE].
Defined.
Definition extension_case G W R d T k E a F :
 branch extension_rule G W R d T (Succ W) (query k (binary GExtend E a) F) (result W R d T k E a F).
Proof.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C extension_rule R d T (Succ W) Context [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;binary GExtend E a;F] 0 eq_refl (here _ _)) as HK;
  pose proof (argument C extension_rule R d T (Succ W) Context [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;binary GExtend E a;F] 1 eq_refl (here _ _)) as HI;
  pose proof (argument C extension_rule R d T (Succ W) Context [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;binary GExtend E a;F] 2 eq_refl (here _ _)) as HO;
  pose proof (recursive_premise C extension_rule R d T (Succ W) (query k (binary GExtend E a) F) 0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
  pose proof (external_premise C extension_rule R d T (Succ W) (query k (binary GExtend E a) F) 0 Shift [Zero;Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
 cbn [nth] in HK,HI,HO;unfold up in HI;rewrite binary_rename in HI.
 eapply introduce.
 - apply under;exact (variable_bound 5 W G 2 ltac:(lia)).
 - apply under;exact (variable_bound 5 W G 4 ltac:(lia)).
 - apply symmetry;exact HO.
 - eapply transport;[|exact HP];split;[exact HK|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]].
 - eapply transport;[|exact HS];split;[apply eq_reflexivity|split;[exact HK|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_view G W R d T k E a F (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (fact T (Succ W) k (binary GExtend E a) F)) : derives G (result W R d T k E a F).
Proof. eapply cases;[|exact HM|exact HF].
 split;[apply empty_rejects_extension|split;[apply extension_case|exact tt]]. Defined.
Definition empty_value G W R d T k F (HM:derives G (model W R d T (Succ W)))
 (HF:derives G (fact T (Succ W) k (atom GEmpty) F)) : derives G (Eq F (atom GEmpty)).
Proof.
 eapply cases;[|exact HM|exact HF].
 split.
 - unfold branch,raise;cbn [rename_formula];unfold atom;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.numeral_rename.
   match goal with |-derives ?C _=>pose proof (argument C empty_rule R d T (Succ W) Context
     [Var 0;atom GEmpty;atom GEmpty] [k;atom GEmpty;F] 2 eq_refl (here _ _)) as H end.
   cbn [nth] in H;apply symmetry;exact H.
 - split;[|exact tt]. unfold branch;apply false_elim.
   match goal with |-derives ?C _=>pose proof (argument C extension_rule R d T (Succ W) Context
    [Var 0;binary GExtend (Var 1) (Var 3);binary GExtend (Var 2) (Var 4)] [k;atom GEmpty;F] 1 eq_refl (here _ _)) as H end.
   cbn [nth] in H;unfold up,atom in H;rewrite ArithmeticCallSyntax.ArithmeticCallSyntax.numeral_rename in H;unfold binary in H.
   eapply unary_small with (i:=tag_number GEmpty);[cbn;lia|exact H].
Defined.
End ArithmeticOffsetEnvironmentView.
Print Assumptions ArithmeticOffsetEnvironmentView.node_view.
Print Assumptions ArithmeticOffsetEnvironmentView.empty_value.
