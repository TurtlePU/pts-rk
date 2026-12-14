(** A genuine greedy application which returns a lambda necessarily computed
    a function lambda and substituted its computed argument in the body.
    This exposes both actual child observations independently of typing. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment ArithmeticTypedShiftLambda ArithmeticTypedApplication ArithmeticSourceModelWitnesses ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticParallelPassUniquenessSyntax ArithmeticRankedSelectionOrigin.
Module ArithmeticGreedyReturningApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation App:=(binary TApp).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition output G p n t u v (E:derives G (Eq u v)) (H:derives G (obs p n t u)):derives G (obs p n t v).
Proof. eapply or_elim;[exact H|apply or_left,and_intro;[eapply and_left;apply here|eapply transitivity;[eapply and_right;apply here|apply under;exact E]]|apply or_right;eapply ArithmeticFactTransport.transport;[|apply here];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply under;exact E|exact tt]]]]. Defined.
Definition returning G p F U a b (E:derives G (effect p F U (Lam a b))):derives G (beta p F U (Lam a b)).
Proof.
 eapply or_elim;[exact E| |apply here]. apply false_elim;eapply imp_elim;[apply ArithmeticTypedApplication.not_lambda|]. eapply ArithmeticTypedShiftLambda.shape_equal;[eapply and_right;apply here|apply ArithmeticTypedEnvironment.lambda_intro].
Defined.
Definition open_beta G p F U v X (H:derives G (beta p F U v)) (use:forall J g A c,ext G J g->derives J (Eq (rename_term g F) (Lam A c))->derives J (contracted (ren g p) c (rename_term g U) (rename_term g v))->derives J (rename_formula g X)):derives G X.
Proof. eapply eliminate;[|exact H];unfold raise;eapply (use _ (fun i=>2+i) (Var 1) (Var 0));[apply ArithmeticSourceModelWitnesses.under_block|eapply and_left;apply here|eapply and_right;apply here]. Defined.
Theorem application G p n t u a b X (M:derives G (frame p)) (E:derives G (obs p n (App t u) (Lam a b)))
 (use:forall J f A c U,ext G J f->derives J (obs (ren f p) (rename_term f n) (rename_term f t) (Lam A c))->derives J (obs (ren f p) (rename_term f n) (rename_term f u) U)->derives J (contracted (ren f p) c U (Lam (rename_term f a) (rename_term f b)))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G p AppNode n t u (Lam a b));[eapply ArithmeticParallelPassNodeView.node;[exact M|exact E]|].
 intros K f m F U J;pose proof (and_left _ _ _ J) as lf;pose proof (and_left _ _ _ (and_right _ _ _ J)) as ru;pose proof (and_right _ _ _ (and_right _ _ _ J)) as eff.
 rewrite binary_rename in eff;eapply (open_beta K (ren f p) F U _ (rename_formula f X));[apply returning;exact eff|].
 intros L g A c m1 fs sb;pose (h:=fun i=>g (f i));assert (m2:ext G L h) by (intros Z H;unfold h;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (m1 _ (m _ H))).
 pose proof (m1 _ lf) as f1;rewrite obs_rename,!ArithmeticEquality.rename_term_comp in f1;change (derives K (obs (ren f p) (rename_term f n) (rename_term f u) U)) in ru;pose proof (m1 _ ru) as u1;rewrite obs_rename,!ArithmeticEquality.rename_term_comp in u1.
 rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext (ren g (ren f p)) (ren h p) _ _ _ (fun i=>ArithmeticEquality.rename_term_comp (p i) g f)) in f1. rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext (ren g (ren f p)) (ren h p) _ _ _ (fun i=>ArithmeticEquality.rename_term_comp (p i) g f)) in u1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp;eapply (use L h A c (rename_term g U) m2);[eapply output;[exact fs|exact f1]|exact u1|].
 unfold contracted,ren in sb|-*;rewrite binary_rename,!ArithmeticEquality.rename_term_comp in sb;exact sb.
Qed.
End ArithmeticGreedyReturningApplication.
Print Assumptions ArithmeticGreedyReturningApplication.application.
