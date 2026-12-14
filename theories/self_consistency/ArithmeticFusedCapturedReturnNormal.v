(** Normality of the literal environment obtained by one insertion at any cutoff.
    Each entry shift is recovered in the compact syntax table from its three
    bounded fields. The output stays in the original environment invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula
 ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticCallBounds
 ArithmeticPairSquaring ArithmeticStrongInduction ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticEnvironmentMapProgram
 ArithmeticClauseAssignments ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticShiftHeadRecovery ArithmeticPolynomialShiftSyntax
 ArithmeticPolynomialEnvironmentBounds ArithmeticAdditionCancellation ArithmeticNormalEnvironmentBounds ArithmeticNormalCallBounds
 ArithmeticStructuralCallBounds ArithmeticNormalShift ArithmeticEnvironmentInvariantConstructors ArithmeticEnvironmentInvariantViews
 ArithmeticFusedClosureShiftPrice ArithmeticFusedAtomicAppendBudget ArithmeticFusedZeroSelection ArithmeticFusedRankOneReplaySyntax.
Module ArithmeticFusedCapturedReturnNormal.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDigitSubstitution.ArithmeticDigitSubstitution
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticPrefixRules.ArithmeticPrefixRules
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module M:=ArithmeticEnvironmentMapProgram.ArithmeticEnvironmentMapProgram.
Local Abbreviation env:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation capacity:=ArithmeticPolynomialShiftSyntax.capacity.
Local Abbreviation ext:= (ArithmeticCheckerProgram.binary GExtend).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h) in field v].
Definition ready K B W R T n b:=And (conditions K) (And (ArithmeticCheckerFacts.model B R (Succ B))
 (And (M.model W R (Succ B) T (Succ W)) (And (Le n b)
 (And (Le b (worker_bound K)) (Le (capacity b b) (syntax_bound K)))))).
Lemma ready_ren K B W R T n b f : rename_formula f (ready K B W R T n b)=
 ready (rename_parameters f K) (rename_term f B) (rename_term f W) (rename_term f R) (rename_term f T)
 (rename_term f n) (rename_term f b).
Proof. unfold ready;cbn [rename_formula rename_term];rewrite conditions_rename,ArithmeticCheckerFacts.model_rename,
 M.model_rename,ArithmeticPolynomialShiftSyntax.capacity_rename;reflexivity. Qed.
Definition entry G K B W R T n b c a u (run:derives G (ready K B W R T n b))
 (cut:derives G (Le c b)) (arg:derives G (Le a b)) (value:derives G (Le u b)) (old:derives G (nf K n a))
 (shifted:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [c;a;u])):derives G (nf K (Succ n) u).
Proof.
 pose proof (and_left _ _ _ run) as mk.
 assert (low:derives G (ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Shift [c;a;u])).
 { eapply (ArithmeticShiftHeadRecovery.recover G B R (syntax_bound K) (syntax_table K)
   (ArithmeticPolynomialShiftSyntax.query b b) a c u);[field run|exact (original_model _ _ mk)|field run|exact shifted|].
   eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact cut|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[exact arg|].
   apply ArithmeticStructuralCallBounds.pair_monotone;[eapply transitive;[exact value|apply ArithmeticPairSquaring.lower]|apply reflexive]. }
 assert (depth:derives G (Le n (Add (worker_bound K) (worker_bound K)))) by
   (eapply transitive;[field run|eapply transitive;[field run|apply ArithmeticAdditionCancellation.extend_right]]).
 pose proof (ArithmeticNormalEnvironmentBounds.lower G _ _ _ _ _ n (capacities _ _ mk) depth) as heads.
 assert (small:derives G (Le u (worker_bound K))) by (eapply transitive;[exact value|field run]).
 eapply (ArithmeticNormalShift.normal_shift G true (normal_bound K) (syntax_bound K) (syntax_table K)
  (normal_table K) n c a u);[exact (original_model _ _ mk)|exact (normal_model _ _ mk)|exact old|exact low| |].
 - eapply transitive;[apply ArithmeticStructuralCallBounds.call_mono;exact small|field heads].
 - eapply ArithmeticNormalEnvironmentBounds.normal_head;[exact (capacities _ _ mk)|apply successor_monotone;exact depth|exact small].
Defined.
Definition env_head G K B W R T n b F (run:derives G (ready K B W R T n b)) (small:derives G (Le F b)):
 derives G (Le (invoke Context [Succ n;F]) (entry_bound K)).
Proof. eapply ArithmeticNormalEnvironmentBounds.invariant_head;[exact (capacities _ _ (and_left _ _ _ run))| |].
 - apply successor_monotone;eapply transitive;[field run|eapply transitive;[field run|apply ArithmeticAdditionCancellation.extend_right]].
 - eapply transitive;[exact small|field run].
Defined.

Definition point K W T n b E c F:=Imp (Le E b) (Imp (M.fact T (Succ W) c E F)
 (Imp (env K n E) (env K (Succ n) F))).
Definition at_code K W T n b E:=alls 2 b (point (up_parameters 2 K) (up 2 W) (up 2 T)
 (up 2 n) (up 2 b) (up 2 E) (Var 1) (Var 0)).
Definition property K W T n b:=at_code (rename_parameters Datatypes.S K) (shift_term W) (shift_term T)
 (shift_term n) (shift_term b) (Var 0).
Lemma at_bounded K W T n b E : bounded (at_code K W T n b E).
Proof. apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply M.fact_bounded|apply bounded_imp;apply ArithmeticHereditaryNormalSyntax.environment_bounded]]. Qed.
Lemma point_ren K W T n b E c F f : rename_formula f (point K W T n b E c F)=
 point (rename_parameters f K) (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f b)
 (rename_term f E) (rename_term f c) (rename_term f F).
Proof. unfold point;cbn [rename_formula rename_term];rewrite M.fact_rename,!ArithmeticHereditaryNormalSyntax.environment_rename;reflexivity. Qed.
Lemma point_sub K W T n b E c F f : subst_formula f (point K W T n b E c F)=
 point (subst_parameters f K) (subst_term f W) (subst_term f T) (subst_term f n) (subst_term f b)
 (subst_term f E) (subst_term f c) (subst_term f F).
Proof. unfold point;cbn [subst_formula subst_term];rewrite M.fact_subst,!ArithmeticHereditaryNormalSyntax.environment_subst;reflexivity. Qed.
Lemma at_ren K W T n b E f : rename_formula f (at_code K W T n b E)=
 at_code (rename_parameters f K) (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f b) (rename_term f E).
Proof. unfold at_code;rewrite all_block_rename,point_ren,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma at_sub K W T n b E f : subst_formula f (at_code K W T n b E)=
 at_code (subst_parameters f K) (subst_term f W) (subst_term f T) (subst_term f n) (subst_term f b) (subst_term f E).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst K W T n b E : inst E (property K W T n b)=at_code K W T n b E.
Proof. unfold property,inst;rewrite at_sub,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_ren K W T n b f : rename_formula (lift_rename f) (property K W T n b)=
 property (rename_parameters f K) (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f b).
Proof. unfold property;rewrite at_ren,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property K W T n b : past (property K W T n b)=before
 (property (rename_parameters Datatypes.S K) (shift_term W) (shift_term T) (shift_term n) (shift_term b)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_ren;reflexivity. Qed.
Definition use_at G K W T n b E c F (ih:derives G (at_code K W T n b E))
 (bc:derives G (Le c b)) (be:derives G (Le E b)) (bf:derives G (Le F b))
 (map0:derives G (M.fact T (Succ W) c E F)) (old:derives G (env K n E)): derives G (env K (Succ n) F).
Proof.
 pose (s:=fun i:nat=>match i with 0=>F|_=>c end).
 assert (small:forall i,i<2->derives G (Le (s i) b)) by (intros [|[|i]] hi;try lia;[exact bf|exact bc]).
 pose proof (assigned 2 G b _ s small ih) as H;rewrite point_sub,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H be) map0) old).
Defined.
Definition prior_value G K W T n b E a (ih:derives G (before (property K W T n b) E))
 (sm:derives G (Le (Succ a) E)): derives G (at_code K W T n b a).
Proof. pose proof (use_row G _ E a ih sm) as H;rewrite property_inst in H;exact H. Defined.

Definition empty_value G K B W R T n b F (run:derives G (ready K B W R T n b))
 (small:derives G (Le F b)) (shape:derives G (Eq (atom GEmpty) F)):derives G (env K (Succ n) F).
Proof.
 eapply ArithmeticFactTransport.transport with (xs:=[Succ n;atom GEmpty]);
  [split;[apply eq_reflexivity|split;[exact shape|exact tt]]|].
 eapply ArithmeticEnvironmentInvariantConstructors.empty;[exact (entry_model _ _ (and_left _ _ _ run))|].
 eapply env_head;[exact run|eapply left_equality;[apply symmetry;exact shape|exact small]].
Defined.
Definition empty_step G K B W R T n b c E F
 (run:derives G (ready K B W R T n b)) (small:derives G (Le F b)):
 branch M.empty_rule G W R (Succ B) T (Succ W) (M.query c E F) (env K (Succ n) F).
Proof.
 pose proof (push 1 W G _ run) as pr;unfold raise in pr;rewrite ready_ren in pr.
 pose proof (push 1 W G _ small) as pf.
 unfold branch,raise;rewrite ArithmeticHereditaryNormalSyntax.environment_rename.
 match goal with |-derives ?C _=>pose proof (argument C M.empty_rule R (Succ B) T (Succ W)
  Context [Var 0;atom GEmpty;atom GEmpty] [c;E;F] 2 eq_refl (here _ _)) as eq end.
 eapply empty_value;[relax pr|relax pf|exact eq].
Defined.

Definition extension_value G K B W R T n b E F c k e a f u
 (run:derives G (ready K B W R T n b)) (bc:derives G (Le c b)) (be:derives G (Le E b)) (bf:derives G (Le F b))
 (past0:derives G (before (property K W T n b) E)) (old:derives G (env K n E))
 (ec:derives G (Eq k c)) (ee:derives G (Eq (ext e a) E)) (ef:derives G (Eq (ext f u) F))
 (mapped:derives G (M.fact T (Succ W) k e f)) (shifted:derives G (ArithmeticCheckerFacts.fact R (Succ B) Shift [k;a;u])):
 derives G (env K (Succ n) F).
Proof.
 pose proof (entry_model _ _ (and_left _ _ _ run)) as model0.
 assert (olde:derives G (env K n (ext e a))).
 { eapply ArithmeticFactTransport.transport;[|exact old];split;[apply eq_reflexivity|split;[apply symmetry;exact ee|exact tt]]. }
 pose proof (ArithmeticEnvironmentInvariantViews.extension_view G Lookup (entry_bound K) (normal_table K)
 (Succ (normal_bound K)) (entry_table K) (Succ (entry_bound K)) n e a model0 olde) as parts.
 assert (kb:derives G (Le k b)) by (eapply left_equality;[apply symmetry;exact ec|exact bc]).
 assert (eb:derives G (Le (ext e a) b)) by (eapply left_equality;[apply symmetry;exact ee|exact be]).
 assert (fb:derives G (Le (ext f u) b)) by (eapply left_equality;[apply symmetry;exact ef|exact bf]).
 assert (ih:derives G (at_code K W T n b e)) by (eapply prior_value;[exact past0|eapply right_equality;[exact ee|apply first_bound]]).
 eapply ArithmeticFactTransport.transport with (xs:=[Succ n;ext f u]);[split;[apply eq_reflexivity|split;[exact ef|exact tt]]|].
 eapply ArithmeticEnvironmentInvariantConstructors.extension;[exact model0| | |].
 - eapply (use_at G K W T n b e k f ih kb);[| |exact mapped|exact (and_left _ _ _ parts)].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact eb].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact fb].
 - eapply entry;[exact run|exact kb| | |exact (and_right _ _ _ parts)|exact shifted].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact eb].
   + eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|exact fb].
 - eapply env_head;[exact run|exact fb].
Defined.

Definition extension_step G K B W R T n b c E F
 (run:derives G (ready K B W R T n b)) (bc:derives G (Le c b)) (be:derives G (Le E b)) (bf:derives G (Le F b))
 (ih:derives G (before (property K W T n b) E)) (old:derives G (env K n E)):
 branch M.extension_rule G W R (Succ B) T (Succ W) (M.query c E F) (env K (Succ n) F).
Proof.
 pose proof (push 5 W G _ run) as pr;unfold raise in pr;rewrite ready_ren in pr.
 pose proof (push 5 W G _ bc) as pc;pose proof (push 5 W G _ be) as pe;pose proof (push 5 W G _ bf) as pf.
 pose proof (push 5 W G _ ih) as pi;unfold raise in pi;rewrite before_rename,property_ren in pi.
 pose proof (push 5 W G _ old) as po;unfold raise in po;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in po.
 unfold branch,raise;rewrite ArithmeticHereditaryNormalSyntax.environment_rename.
 match goal with |-derives ?C _=>
  pose proof (argument C M.extension_rule R (Succ B) T (Succ W) Context
    [Var 0;ext (Var 1) (Var 3);ext (Var 2) (Var 4)] [c;E;F] 0 eq_refl (here _ _)) as eqc;
  pose proof (argument C M.extension_rule R (Succ B) T (Succ W) Context
    [Var 0;ext (Var 1) (Var 3);ext (Var 2) (Var 4)] [c;E;F] 1 eq_refl (here _ _)) as eqe;
  pose proof (argument C M.extension_rule R (Succ B) T (Succ W) Context
    [Var 0;ext (Var 1) (Var 3);ext (Var 2) (Var 4)] [c;E;F] 2 eq_refl (here _ _)) as eqf;
  pose proof (recursive_premise C M.extension_rule R (Succ B) T (Succ W) (M.query c E F)
    0 Context [Var 0;Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as mapped;
  pose proof (external_premise C M.extension_rule R (Succ B) T (Succ W) (M.query c E F)
    0 Shift [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as shifted end.
 eapply extension_value;[relax pr|relax pc|relax pe|relax pf|relax pi|relax po|exact eqc|exact eqe|exact eqf|exact mapped|exact shifted].
Defined.
Definition at_step G K B W R T n b E (run:derives G (ready K B W R T n b))
 (past0:derives G (before (property K W T n b) E)):derives G (at_code K W T n b E).
Proof.
 pose proof (push 2 b G _ run) as pr;unfold raise in pr;rewrite ready_ren in pr.
 pose proof (push 2 b G _ past0) as pp;unfold raise in pp;rewrite before_rename,property_ren in pp.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pr))) as pm.
 eapply M.cases;[|relax pm|apply under,here].
 split;[eapply empty_step;[relax pr|relax (variable_bound 2 b G 0 ltac:(lia))]|split;[|exact tt]].
 eapply extension_step;[relax pr|relax (variable_bound 2 b G 1 ltac:(lia))|apply under,under,here|
  relax (variable_bound 2 b G 0 ltac:(lia))|relax pp|apply here].
Defined.
Definition all_values G K B W R T n b (run:derives G (ready K B W R T n b)):
 derives G (All (property K W T n b)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S run) as pr;rewrite ready_ren in pr.
 apply all_intro,imp_intro;eapply at_step;[relax pr|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property K W T n b)) end;apply here.
Defined.
Definition preserve G K B W R T n b E c F (run:derives G (ready K B W R T n b))
 (bc:derives G (Le c b)) (be:derives G (Le E b)) (bf:derives G (Le F b))
 (mapped:derives G (M.fact T (Succ W) c E F)) (old:derives G (env K n E)):derives G (env K (Succ n) F).
Proof.
 pose proof (all_elim G _ E (all_values G K B W R T n b run)) as ih;rewrite property_inst in ih.
 eapply use_at;[exact ih|exact bc|exact be|exact bf|exact mapped|exact old].
Defined.

Definition unit G J K m B W R T n c E F (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (src:derives G (ArithmeticCheckerFacts.model B R (Succ B))) (mt:derives G (M.model W R (Succ B) T (Succ W)))
 (depth:derives G (Le n (ArithmeticFusedAtomicAppendBudget.budget m)))
 (cut:derives G (Le c (ArithmeticFusedAtomicAppendBudget.budget m)))
 (before:derives G (Le E (ArithmeticFusedAtomicAppendBudget.budget m)))
 (after:derives G (Le F (ArithmeticFusedAtomicAppendBudget.budget m)))
 (mapped:derives G (M.fact T (Succ W) c E F)) (old:derives G (env K n E)):derives G (env K (Succ n) F).
Proof.
 set (b:=ArithmeticFusedAtomicAppendBudget.budget m) in *.
 assert (cost_s:derives G (Le (ArithmeticFusedClosureShiftPrice.cost b) (syntax_bound K))) by
   (eapply transitive;[|field room];unfold ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick).
 assert (cost_w:derives G (Le (ArithmeticFusedClosureShiftPrice.cost b) (worker_bound K))) by
   (eapply transitive;[|field room];unfold ArithmeticFusedRankOneReplaySyntax.cost;ArithmeticFusedZeroSelection.pick).
 assert (seed_b:derives G (Le b (ArithmeticFusedClosureShiftPrice.seed b))) by
   (unfold ArithmeticFusedClosureShiftPrice.seed;ArithmeticFusedZeroSelection.pick).
 eapply (preserve G K B W R T n b E c F);[|exact cut|exact before|exact after|exact mapped|exact old].
 apply and_intro;[field room|apply and_intro;[exact src|apply and_intro;[exact mt|apply and_intro;[exact depth|apply and_intro]]]].
 - eapply transitive;[exact seed_b|eapply transitive;[|exact cost_w];unfold ArithmeticFusedClosureShiftPrice.cost;ArithmeticFusedZeroSelection.pick].
 - eapply ArithmeticPolynomialEnvironmentBounds.shift_cover;[|exact seed_b|exact seed_b].
   eapply transitive;[|exact cost_s];unfold ArithmeticFusedClosureShiftPrice.cost;ArithmeticFusedZeroSelection.pick.
Defined.
End ArithmeticFusedCapturedReturnNormal.
Print Assumptions ArithmeticFusedCapturedReturnNormal.unit.
