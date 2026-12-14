(** Derive beta-call eligibility from source normality and the retained source
    classifier. In particular no non-lambda or strict-rank premise is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticNormalInversion ArithmeticFactTransport
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypedReplacementSyntax ArithmeticTypedRankDescent ArithmeticTypedProductGrades ArithmeticTypedLambdaBody.
Module ArithmeticJointBetaInputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.

Definition source_head G P k f u (MP:derives G (conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u))) :
 derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) ArithmeticNormalizedProgram.AtomicNormal [k;f]).
Proof.
 pose proof (ArithmeticNormalAtomicView.normal_atomic G TApp (normal_bound P) (syntax_table P)
  (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) k _ ltac:(discriminate)
  (normal_model G P MP) HN) as H.
 exact (and_left _ _ _ (ArithmeticNormalViews.node_children G AppNode (normal_bound P) (syntax_table P)
  (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)) k f u (normal_model G P MP) H)).
Defined.
Definition source_not_lambda G P k f u (MP:derives G (conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u))) : derives G (Not (lambda f)).
Proof.
 pose proof (normal_model G P MP) as M.
 pose proof (source_head G P k f u MP HN) as A.
 apply imp_intro.
 pose proof (push 2 f (lambda f::G) _ (under _ _ _ M)) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 2 f (lambda f::G) _ (under _ _ _ A)) as PA;unfold raise in PA;rewrite ArithmeticNormalizedFacts.fact_rename in PA;cbn [map rename_term] in PA.
 eapply (eliminate 2 f);[|apply here].
 unfold raise;cbn [rename_formula].
 eapply (ArithmeticNormalInversion.atomic_no_lambda _ (up 2 (normal_bound P))
  (up 2 (syntax_table P)) (up 2 (Succ (syntax_bound P))) (up 2 (normal_table P))
  (up 2 (Succ (normal_bound P))) (up 2 k) (Var 1) (Var 0));[apply under;exact PM|].
 eapply ArithmeticFactTransport.transport;[|apply under;exact PA].
 split;[apply eq_reflexivity|split;[apply here|exact tt]].
Defined.

Definition source_bounds G P r k C f u A B Ann body a av b bv
 (MP:derives G (conditions P))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (HH:derives G (ArithmeticTypedReplacementSyntax.head_change P r k C f (binary TPi A B) (binary TLam Ann body))) :
 derives G (ArithmeticTypedProductGrades.bounds av bv r).
Proof. eapply ArithmeticTypedRankDescent.head_change_bounds;
 [exact MP|exact HA|exact TA|exact TB|exact NA|exact NB|exact (source_not_lambda G P k f u MP HN)|exact HH]. Defined.

Definition output Q q n D Ann body A B av bv:=And (Le av q) (And (Le bv (Succ q))
 (And (ArithmeticTypedLambdaBody.result (normal_bound Q) (normal_table Q) n D Ann body A B)
 (And (ArithmeticHereditaryNormalSyntax.normal Q n Ann)
 (ArithmeticHereditaryNormalSyntax.normal Q (Succ n) body)))).
Lemma output_bounded Q q n D Ann body A B av bv : bounded (output Q q n D Ann body A B av bv).
Proof. unfold output;apply bounded_and;[constructor|apply bounded_and;[constructor|apply bounded_and;
 [apply ArithmeticTypedLambdaBody.result_bounded|apply bounded_and;apply ArithmeticHereditaryNormalSyntax.normal_bounded]]]. Qed.
Definition beta G P Q q k C f u A B Ann body Anew Bnew n D a av b bv
 (MP:derives G (conditions P)) (MQ:derives G (conditions Q))
 (HN:derives G (ArithmeticHereditaryNormalSyntax.normal P k (binary TApp f u)))
 (HA:derives G (ArithmeticHereditaryNormalSyntax.normal P k A))
 (TA:derives G (typing P k C A (unary TSort a)))
 (TB:derives G (typing P (Succ k) (binary GExtend C A) B (unary TSort b)))
 (NA:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;av]))
 (NB:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [b;bv]))
 (HH:derives G (ArithmeticTypedReplacementSyntax.head_change P (Succ q) k C f (binary TPi A B) (binary TLam Ann body)))
 (TF:derives G (typing Q n D (binary TLam Ann body) (binary TPi Anew Bnew)))
 (NF:derives G (ArithmeticHereditaryNormalSyntax.normal Q n (binary TLam Ann body))) :
 derives G (output Q q n D Ann body Anew Bnew av bv).
Proof.
 pose proof (source_bounds G P (Succ q) k C f u A B Ann body a av b bv MP HN HA TA TB NA NB HH) as HB.
 pose proof (ArithmeticNormalViews.node_children G LamNode (normal_bound Q) (syntax_table Q)
  (Succ (syntax_bound Q)) (normal_table Q) (Succ (normal_bound Q)) n Ann body (normal_model G Q MQ) NF) as NC.
 apply and_intro;[apply reflects;eapply and_left;exact HB|].
 apply and_intro;[eapply and_right;exact HB|].
 apply and_intro;[|exact NC].
 exact (ArithmeticTypedLambdaBody.body G (normal_bound Q) (syntax_table Q) (Succ (syntax_bound Q))
  (normal_table Q) n D Ann body Anew Bnew (normal_model G Q MQ) (and_left _ _ _ NC) TF).
Defined.
End ArithmeticJointBetaInputs.
Print Assumptions ArithmeticJointBetaInputs.source_not_lambda.
Print Assumptions ArithmeticJointBetaInputs.source_bounds.
Print Assumptions ArithmeticJointBetaInputs.beta.
