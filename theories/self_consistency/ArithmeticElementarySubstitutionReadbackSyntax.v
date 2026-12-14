(** Three original readbacks and fixed elementary destination capacities. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDomainDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks
 ArithmeticReadbackCommonChain ArithmeticForwardState ArithmeticElementaryForwardSyntax
 ArithmeticElementaryForwardCapacity ArithmeticWitnessAssignments.
From PTSrk.SelfConsistency Require Import ArithmeticElementaryReadbackForwardSyntax ArithmeticElementaryReadbackForward ArithmeticSubstitutionReadbackSquare ArithmeticCountedModelBounds ArithmeticHornModelSubstitution ArithmeticNeutralTraceSetup.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From PTSrk.SelfConsistency Require Import ArithmeticElementarySubstitutionSquareSyntax ArithmeticElementarySubstitutionSquare ArithmeticUniformSubstitutionReadback ArithmeticCommonStandardChain ArithmeticFiniteSetActions ArithmeticClauseAssignments ArithmeticModelCarrier.
Module ArithmeticElementarySubstitutionReadbackSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.



(** f: the original three readback inputs and Substitute input (0--23),
    followed by destination original/normalized carriers and tables (24--27). *)
Definition source (f:nat->term):=ArithmeticUniformSubstitutionReadback.source f.
Definition target (f:nat->term):=ArithmeticUniformSubstitutionReadback.target f.
Lemma source_rename f rho : rename_term rho (source f)=source (fun z=>rename_term rho (f z)).
Proof. apply ArithmeticUniformSubstitutionReadback.source_rename. Qed.
Lemma source_subst f sigma : subst_term sigma (source f)=source (fun z=>subst_term sigma (f z)).
Proof. apply ArithmeticUniformSubstitutionReadback.source_subst. Qed.
Lemma target_rename f rho : rename_term rho (target f)=target (fun z=>rename_term rho (f z)).
Proof. apply ArithmeticUniformSubstitutionReadback.target_rename. Qed.
Lemma target_subst f sigma : subst_term sigma (target f)=target (fun z=>subst_term sigma (f z)).
Proof. apply ArithmeticUniformSubstitutionReadback.target_subst. Qed.
Definition limit (f:nat->term):=ArithmeticElementaryForwardCapacity.limit (Add (target f) (f 9)).
Lemma limit_rename f rho : rename_term rho (limit f)=limit (fun z=>rename_term rho (f z)).
Proof. unfold limit;rewrite ArithmeticElementaryForwardCapacity.limit_rename;cbn [rename_term];rewrite target_rename;reflexivity. Qed.
Definition destination (f:nat->term):=And (model (f 24) (f 25) (Succ (f 24)))
 (And (ArithmeticNormalizedFacts.model (f 26) (f 25) (Succ (f 24)) (f 27) (Succ (f 26)))
 (And (Le (limit f) (f 24)) (Le (limit f) (f 26)))).
Lemma destination_rename f rho : rename_formula rho (destination f)=destination (fun z=>rename_term rho (f z)).
Proof. unfold destination;cbn [rename_formula].
 rewrite (model_rename (f 24) (f 25) (Succ (f 24)) rho).
 rewrite (ArithmeticNormalizedFacts.model_rename (f 26) (f 25) (Succ (f 24)) (f 27) (Succ (f 26)) rho).
 cbn [rename_term];rewrite !limit_rename;reflexivity. Qed.
Definition inputs (f:nat->term):=And
 (ArithmeticReadbackCommonChain.input (f 0) (f 1) (f 2) (f 3) (Succ (f 14)) (f 15) (f 17) (f 16))
 (And (ArithmeticReadbackCommonChain.input (f 4) (f 5) (f 6) (f 7) (f 14) (f 18) (f 20) (f 19))
 (And (ArithmeticReadbackCommonChain.input (f 8) (f 9) (f 10) (f 11) (f 14) (f 21) (f 23) (f 22))
 (And (model (f 12) (f 13) (Succ (f 12)))
 (And (fact (f 13) (Succ (f 12)) Substitute [Zero;f 18;f 15;f 21]) (destination f))))).
Lemma inputs_rename f rho : rename_formula rho (inputs f)=inputs (fun z=>rename_term rho (f z)).
Proof. unfold inputs;cbn [rename_formula].
 rewrite (ArithmeticReadbackCommonChain.input_rename (f 0) (f 1) (f 2) (f 3) (Succ (f 14)) (f 15) (f 17) (f 16) rho).
 rewrite (ArithmeticReadbackCommonChain.input_rename (f 4) (f 5) (f 6) (f 7) (f 14) (f 18) (f 20) (f 19) rho).
 rewrite (ArithmeticReadbackCommonChain.input_rename (f 8) (f 9) (f 10) (f 11) (f 14) (f 21) (f 23) (f 22) rho).
 rewrite (model_rename (f 12) (f 13) (Succ (f 12)) rho).
 rewrite (fact_rename (f 13) (Succ (f 12)) Substitute [Zero;f 18;f 15;f 21] rho).
 rewrite destination_rename;reflexivity. Qed.
Definition parameters (f:nat->term) R P Q K L z:=match z with
 |0=>source f|1=>R|2=>target f|3=>P|4=>Q|5=>K|6=>L|7=>f 14|8=>f 15|9=>f 16|10=>f 18|11=>f 19|12=>f 21|13=>f 9|14=>f 22|15=>f 24|16=>f 25|17=>f 26|_=>f 27 end.
Definition storage f:=ArithmeticFiniteSetActions.capacity (Succ (target f)).
Lemma storage_rename f rho : rename_term rho (storage f)=storage (fun z=>rename_term rho (f z)).
Proof. unfold storage,ArithmeticFiniteSetActions.capacity;cbn [rename_term];rewrite target_rename;reflexivity. Qed.
Definition point f P:=And (model (target f) P (Succ (target f)))
 (ArithmeticElementarySubstitutionSquareSyntax.output (parameters f Zero P Zero Zero Zero)).
Definition package f:=BEx (storage f) (point (fun z=>shift_term (f z)) (Var 0)).
Lemma point_rename f P rho : rename_formula rho (point f P)=point (fun z=>rename_term rho (f z)) (rename_term rho P).
Proof. unfold point;cbn [rename_formula];rewrite model_rename,ArithmeticElementarySubstitutionSquareSyntax.output_rename;cbn [rename_term];rewrite !target_rename.
 unfold ArithmeticElementarySubstitutionSquareSyntax.output,ArithmeticElementarySubstitutionSquareSyntax.answer,ArithmeticElementarySubstitutionSquareSyntax.readback,ArithmeticElementarySubstitutionSquareSyntax.bound;cbn [parameters];rewrite source_rename,target_rename;reflexivity. Qed.
Lemma point_subst f P sigma : subst_formula sigma (point f P)=point (fun z=>subst_term sigma (f z)) (subst_term sigma P).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,ArithmeticElementarySubstitutionSquareSyntax.output_subst;cbn [subst_term];rewrite !target_subst.
 unfold ArithmeticElementarySubstitutionSquareSyntax.output,ArithmeticElementarySubstitutionSquareSyntax.answer,ArithmeticElementarySubstitutionSquareSyntax.readback,ArithmeticElementarySubstitutionSquareSyntax.bound;cbn [parameters];rewrite source_subst,target_subst;reflexivity. Qed.
Lemma source_ext f g (H:forall z,f z=g z) : source f=source g.
Proof. unfold source,ArithmeticUniformSubstitutionReadback.source.
 rewrite (H 0),(H 1),(H 4),(H 5);reflexivity. Qed.
Lemma target_ext f g (H:forall z,f z=g z) : target f=target g.
Proof. unfold target,ArithmeticUniformSubstitutionReadback.target,ArithmeticUniformSubstitutionReadback.source.
 rewrite (H 0),(H 1),(H 4),(H 5),(H 8),(H 9),(H 12);reflexivity. Qed.
Lemma point_ext f g P (H:forall z,f z=g z) : point f P=point g P.
Proof.
 unfold point,ArithmeticElementarySubstitutionSquareSyntax.output,ArithmeticElementarySubstitutionSquareSyntax.answer,ArithmeticElementarySubstitutionSquareSyntax.readback,ArithmeticElementarySubstitutionSquareSyntax.bound.
 cbn [parameters].
 rewrite (source_ext f g H),(target_ext f g H),(H 14),(H 16),(H 19),(H 22),(H 9),(H 26),(H 27).
 reflexivity.
Qed.
Lemma point_inst f P : inst P (point (fun z=>shift_term (f z)) (Var 0))=point f P.
Proof.
 unfold inst;rewrite point_subst;cbn [subst_term replace_zero].
 apply point_ext;intro z;apply instantiate_shift_term.
Qed.
Lemma package_rename f rho : rename_formula rho (package f)=package (fun z=>rename_term rho (f z)).
Proof.
 unfold package,BEx;cbn [rename_formula].
 rewrite point_rename,rename_shift,storage_rename.
 f_equal;f_equal;apply point_ext;intro z;apply rename_shift.
Qed.
Definition introduce G f P (BP:derives G (Le P (storage f)))
 (HP:derives G (point f P)) : derives G (package f).
Proof. apply (ex_intro _ _ P).
 change (derives G (And (Le P (subst_term (replace_zero P) (shift_term (storage f)))) (inst P (point (fun z=>shift_term (f z)) (Var 0))))).
 rewrite instantiate_shift_term,point_inst;apply and_intro;assumption. Defined.
Definition body G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.input (f 0) (f 1) (f 2) (f 3) (Succ (f 14)) (f 15) (f 17) (f 16)).
Proof. eapply and_left;do 0 eapply and_right;exact HI. Defined.
Definition argument G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.input (f 4) (f 5) (f 6) (f 7) (f 14) (f 18) (f 20) (f 19)).
Proof. eapply and_left;do 1 eapply and_right;exact HI. Defined.
Definition contractum G f (HI:derives G (inputs f)) : derives G (ArithmeticReadbackCommonChain.input (f 8) (f 9) (f 10) (f 11) (f 14) (f 21) (f 23) (f 22)).
Proof. eapply and_left;do 2 eapply and_right;exact HI. Defined.
Definition original G f (HI:derives G (inputs f)) : derives G (model (f 12) (f 13) (Succ (f 12))).
Proof. eapply and_left;do 3 eapply and_right;exact HI. Defined.
Definition substituted G f (HI:derives G (inputs f)) : derives G (fact (f 13) (Succ (f 12)) Substitute [Zero;f 18;f 15;f 21]).
Proof. eapply and_left;do 4 eapply and_right;exact HI. Defined.
Definition destination_models G f (HI:derives G (inputs f)) : derives G (destination f).
Proof. do 5 eapply and_right;exact HI. Defined.
End ArithmeticElementarySubstitutionReadbackSyntax.
