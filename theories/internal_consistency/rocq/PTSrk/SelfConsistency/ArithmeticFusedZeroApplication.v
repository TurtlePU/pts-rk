(** The zero-rank application branch for an arbitrary computed function.
    Rank classification of the original dependent product prevents this
    function from exposing a lambda. Inversion in the normalized table gives
    the actual atomic head, including when the function is itself computed. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments
 ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalAtomicView ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax ArithmeticTypedProductGrades ArithmeticTypedRankDescent
 ArithmeticJointBetaInputs ArithmeticFusedZeroHead ArithmeticTypedEnvironment ArithmeticHereditaryConstructors ArithmeticHereditaryProgram
 ArithmeticTypedApplication ArithmeticJointApplicationAssembly ArithmeticFusedBinderAssembly ArithmeticFusedWorkerLeaves ArithmeticFusedWorkerRow.
Module ArithmeticFusedZeroApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition lambda_at G f a b (E:derives G (Eq (binary TLam a b) f)):derives G (lambda f).
Proof.
 unfold lambda;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>b|_=>a end)).
 - intros [|[|z]] Hz;try lia.
   + eapply right_equality;[exact E|apply ArithmeticCallBounds.forget_successor,second_bound].
   + eapply right_equality;[exact E|apply ArithmeticCallBounds.forget_successor,first_bound].
 - rewrite lambda_point_subst,ArithmeticLocalAssignments.assign_up;cbn [subst_term];apply symmetry;exact E.
Defined.
Definition normal_nonlambda G N n f (MN:derives G (conditions N)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal N n f))
 (NL:derives G (Not (lambda f))):derives G (ArithmeticNormalizedFacts.fact (normal_table N) (Succ (normal_bound N)) ArithmeticNormalizedProgram.AtomicNormal [n;f]).
Proof.
 eapply (ArithmeticNormalizedFacts.cases G ArithmeticNormalizedProgram.Normal _ _ _ _ _ [n;f]);[|exact (normal_model G N MN)|exact NF].
 split;[apply ArithmeticNormalAtomicView.atomic_branch|split;[|exact tt]].
 pose proof (push 3 (normal_bound N) G _ NL) as PL;unfold raise,Not in PL;cbn [rename_formula] in PL;rewrite lambda_rename in PL.
 unfold ArithmeticRelativeHornCases.branch;apply false_elim.
 match goal with |-derives ?C _=>
   pose proof (ArithmeticRelativeHornArguments.argument C ArithmeticNormalizedProgram.normal_lambda
     (syntax_table N) (Succ (syntax_bound N)) (normal_table N) (Succ (normal_bound N))
     (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [Var 0;binary TLam (Var 1) (Var 2)] [n;f] 1 eq_refl (here _ _)) as E end.
 eapply imp_elim;[apply under;exact PL|eapply lambda_at;exact E].
Defined.
Definition head G P N k C f u A B a av b bv n F (MP:derives G (conditions P))
 (MN:derives G (conditions N)) (NF:derives G (ArithmeticHereditaryNormalSyntax.normal N n F))
 (Happ:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (CH:derives G (ArithmeticTypedReplacementSyntax.head_change P Zero k C f (binary TPi A B) F)) :
 derives G (ArithmeticNormalizedFacts.fact (normal_table N) (Succ (normal_bound N)) ArithmeticNormalizedProgram.AtomicNormal [n;F]).
Proof.
 apply normal_nonlambda;[exact MN|exact NF|].
 pose proof (ArithmeticJointBetaInputs.source_not_lambda G P k f u MP Happ) as SL.
 apply imp_intro;eapply ArithmeticTypedRankDescent.rank_zero_impossible.
 eapply ArithmeticTypedRankDescent.classified_bounds;[apply under;exact MP|apply under;exact HA|
 apply under;exact TA|apply under;exact TB|apply under;exact NA|apply under;exact NB|].
 eapply imp_elim;[apply under;eapply imp_elim;[exact CH|exact SL]|apply here].
Defined.
Definition reduce G P N Q k C f u A B a av b bv n D E F FT U UT
 (MP:derives G (conditions P)) (MN:derives G (conditions N))
 (Happ:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (NE:derives G (ArithmeticHereditaryNormalSyntax.environment N n E))
 (PF:derives G (ArithmeticTypedReplacementSyntax.point P Q (worker_bound N) (worker_table N) Zero k C n D E f (binary TPi A B) F FT))
 (PU:derives G (ArithmeticTypedReplacementSyntax.point P Q (worker_bound N) (worker_table N) Zero k C n D E u A U UT))
 (BF:derives G (Le (ArithmeticFusedZeroHead.application_head N Zero n F U) (worker_bound N)))
 (BR:derives G (Le (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace
   [Zero;n;E;binary TApp f u;binary TApp F U]) (worker_bound N))) :
 derives G (And (ArithmeticFusedZeroHead.application N Zero n F U) (replaced N Zero n E (binary TApp f u) (binary TApp F U))).
Proof.
 pose proof (and_left _ _ _ PF) as RF. pose proof (and_left _ _ _ PU) as RU.
 pose proof (ArithmeticHereditaryNormal.replace_normal G N Zero n E f F MN RF NE) as NF.
 pose proof (ArithmeticFusedZeroHead.from_head G N Zero n F U MN
   (head _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ MP MN NF Happ HA TA TB NA NB (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ PF))))) BF) as AP.
 apply and_intro;[exact AP|eapply ArithmeticHereditaryConstructors.replace_application;
 [exact (worker_model G N MN)|exact RF|exact RU|exact AP|exact BR]].
Defined.
End ArithmeticFusedZeroApplication.
Print Assumptions ArithmeticFusedZeroApplication.head.
Print Assumptions ArithmeticFusedZeroApplication.reduce.
