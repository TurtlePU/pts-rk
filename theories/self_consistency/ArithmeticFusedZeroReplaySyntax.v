(** Bounded source-code induction for recovering zero-rank hereditary facts
    from a raw replacement whose output is normal. Only the small raw
    carrier controls the hereditary heads. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax
 ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRawReplacementProgram
 ArithmeticRawReplacementCarrier ArithmeticSharedEnvironmentAgreement ArithmeticJointApplicationBounds ArithmeticStructuralCallBounds.
Module ArithmeticFusedZeroReplaySyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition raw W T n E t u:=ArithmeticRawReplacementProgram.fact T (Succ W) ArithmeticRawReplacementProgram.Replace [n;E;t;u].
Definition raw_model P W T:=ArithmeticRawReplacementProgram.model W (syntax_table P) (Succ (syntax_bound P)) T (Succ W).
Definition models P W T U:=And (conditions P) (And (raw_model P W T)
 (And (raw_model P (worker_bound P) U) (Le (ArithmeticJointApplicationBounds.limit W) (worker_bound P)))).
Lemma models_rename P W T U f: rename_formula f (models P W T U)=models (rename_parameters f P) (rename_term f W) (rename_term f T) (rename_term f U).
Proof. unfold models,raw_model;cbn [rename_formula];rewrite conditions_rename,!ArithmeticRawReplacementProgram.model_rename;
 cbn [rename_term];rewrite ArithmeticJointApplicationBounds.limit_rename;reflexivity. Qed.
Module Ranked.
Definition point r P W T t n E u:=Imp (raw W T n E t u) (Imp (normal P n u) (replaced P r n E t u)).
Definition at_code r P W T t:=alls 3 W (point (up 3 r) (up_parameters 3 P) (up 3 W) (up 3 T) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property r P W T:=at_code (shift_term r) (rename_parameters S P) (shift_term W) (shift_term T) (Var 0).
Lemma point_bounded r P W T t n E u:bounded (point r P W T t n E u).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply normal_bounded|apply replaced_bounded]]. Qed.
Lemma point_rename r P W T t n E u f:rename_formula f (point r P W T t n E u)=point (rename_term f r) (rename_parameters f P)
 (rename_term f W) (rename_term f T) (rename_term f t) (rename_term f n) (rename_term f E) (rename_term f u).
Proof. unfold point,raw;cbn [rename_formula];rewrite ArithmeticRawReplacementProgram.fact_rename,normal_rename,replaced_rename;reflexivity. Qed.
Lemma point_subst r P W T t n E u f:subst_formula f (point r P W T t n E u)=point (subst_term f r) (subst_parameters f P)
 (subst_term f W) (subst_term f T) (subst_term f t) (subst_term f n) (subst_term f E) (subst_term f u).
Proof. unfold point,raw;cbn [subst_formula];rewrite ArithmeticRawReplacementProgram.fact_subst,normal_subst,replaced_subst;reflexivity. Qed.
Lemma at_bounded r P W T t: bounded (at_code r P W T t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_rename r P W T t f:rename_formula f (at_code r P W T t)=at_code (rename_term f r) (rename_parameters f P) (rename_term f W) (rename_term f T) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma at_subst r P W T t f:subst_formula f (at_code r P W T t)=at_code (subst_term f r) (subst_parameters f P) (subst_term f W) (subst_term f T) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;cbn [subst_term lifts lift_subst];reflexivity. Qed.
Lemma property_inst r P W T t:inst t (property r P W T)=at_code r P W T t.
Proof. unfold property,inst;rewrite at_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename r P W T f:rename_formula (lift_rename f) (property r P W T)=property (rename_term f r) (rename_parameters f P) (rename_term f W) (rename_term f T).
Proof. unfold property;rewrite at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property r P W T:past (property r P W T)=before (property (shift_term r) (rename_parameters S P) (shift_term W) (shift_term T)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use r G P W T t n E u (I:derives G (at_code r P W T t)) (F:derives G (raw W T n E t u))
 (N:derives G (normal P n u)):derives G (replaced P r n E t u).
Proof.
 pose (a:=fun j=>match j with 0=>u|1=>E|_=>n end).
 assert (B:forall j,j<3->derives G (Le (a j) W)).
 { intros [|[|[|j]]] H;try lia;apply reflects;first
 [exact (field_bound G T (Succ W) Scope [n;E;t;u] 3 F)|exact (field_bound G T (Succ W) Scope [n;E;t;u] 1 F)|
  exact (field_bound G T (Succ W) Scope [n;E;t;u] 0 F)]. }
 pose proof (assigned 3 G W _ a B I) as D;rewrite point_subst,parameters_assign,!assign_up in D.
 exact (imp_elim _ _ _ (imp_elim _ _ _ D F) N). Defined.
Definition child r G P W T t a (I:derives G (before (property r P W T) t)) (B:derives G (Le (Succ a) t)):
 derives G (at_code r P W T a).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a I B) as D;rewrite property_inst in D;exact D. Defined.
Definition capacity r G P W T U n E t u (R:derives G (Le r W)) (M:derives G (models P W T U)) (F:derives G (raw W T n E t u)):
 derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace [r;n;E;t;u]) (worker_bound P)).
Proof.
 assert (B:forall j,derives G (Le (nth j [n;E;t;u] Zero) W)) by
 (intro j;apply reflects;exact (field_bound G T (Succ W) Scope [n;E;t;u] j F)).
 eapply transitive;[|do 3 eapply and_right;exact M].
 eapply transitive;[|apply ArithmeticJointApplicationBounds.replace_cover].
 unfold ArithmeticJointApplicationBounds.replace_limit,ArithmeticHereditaryProgram.query,invoke.
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact R|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact (B 0)|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact (B 1)|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact (B 2)|apply ArithmeticJointApplicationBounds.node_cover]|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact (B 3)|apply ArithmeticJointApplicationBounds.node_cover]|apply reflexive].
Defined.
End Ranked.
Definition point:=Ranked.point Zero.
Definition at_code:=Ranked.at_code Zero.
Definition property:=Ranked.property Zero.
Definition point_bounded:=Ranked.point_bounded Zero.
Definition point_rename:=Ranked.point_rename Zero.
Definition point_subst:=Ranked.point_subst Zero.
Definition at_bounded:=Ranked.at_bounded Zero.
Definition at_rename:=Ranked.at_rename Zero.
Definition at_subst:=Ranked.at_subst Zero.
Definition property_inst:=Ranked.property_inst Zero.
Definition property_rename:=Ranked.property_rename Zero.
Definition past_property:=Ranked.past_property Zero.
Definition use:=Ranked.use Zero.
Definition child:=Ranked.child Zero.
Definition capacity G P W T U n E t u:=Ranked.capacity Zero G P W T U n E t u (zero G W).

Definition export G P W T U op xs (M:derives G (models P W T U))
 (F:derives G (ArithmeticRawReplacementProgram.fact T (Succ W) op xs)) :
 derives G (ArithmeticRawReplacementProgram.fact U (Succ (worker_bound P)) op xs).
Proof. pose proof (original_model G P (and_left _ _ _ M)) as O.
 eapply ArithmeticRawReplacementCarrier.two_model_fact;
 [eapply transitive;[apply ArithmeticJointApplicationBounds.node_cover|eapply transitive;
 [apply ArithmeticJointApplicationBounds.output_cover|do 3 eapply and_right;exact M]]|apply reflexive|exact O|exact O|
 eapply and_left;eapply and_right;exact M|eapply and_left;do 2 eapply and_right;exact M|exact F]. Defined.
Definition get G P W T U E i v (M:derives G (models P W T U))
 (F:derives G (ArithmeticRawReplacementProgram.fact T (Succ W) ArithmeticRawReplacementProgram.Get [E;i;v])):
 derives G (ArithmeticTypedEnvironmentSyntax.get P E i v).
Proof. eapply (ArithmeticSharedEnvironmentAgreement.get_preserved _ false true);
 [eapply and_left;do 2 eapply and_right;exact M|exact (worker_model G P (and_left _ _ _ M))|
 exact (export G P W T U _ _ M F)]. Defined.
Definition shifted G P W T U E F (M:derives G (models P W T U))
 (H:derives G (ArithmeticRawReplacementProgram.fact T (Succ W) ArithmeticRawReplacementProgram.Map [E;F])):
 derives G (ArithmeticHereditaryFacts.fact (worker_table P) (Succ (worker_bound P)) ArithmeticHereditaryProgram.EnvShift [E;F]).
Proof. eapply (ArithmeticSharedEnvironmentAgreement.map_preserved _ false true);
 [eapply and_left;do 2 eapply and_right;exact M|exact (worker_model G P (and_left _ _ _ M))|
 exact (export G P W T U _ _ M H)]. Defined.
End ArithmeticFusedZeroReplaySyntax.
Print Assumptions ArithmeticFusedZeroReplaySyntax.use.
Print Assumptions ArithmeticFusedZeroReplaySyntax.shifted.
