(** A typed neutral head becomes an immediate lambda under raw substitution only at the selected variable. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSubstitutionBinaryConstructors ArithmeticSubstitutionNodeView
 ArithmeticCapturedBinderRead ArithmeticCapturedBetaEndpoint ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticDomainSyntax ArithmeticCallBounds ArithmeticPairDeductions.
From PTSrk.SelfConsistency Require Import ArithmeticScopeConstructors ArithmeticTypedEnvironmentSyntax ArithmeticTypedHeadCases ArithmeticRankedSubstitutionVariable ArithmeticCopiedLambdaOrigin ArithmeticOperationLeaves ArithmeticTreeDeductions ArithmeticNeutralTraceSteps.
Module ArithmeticCapturedSelectedHead.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation app:=(binary TApp).
Local Abbreviation sub Q k a b x:=(fact (syntax_table Q)(Succ(syntax_bound Q)) Substitute [k;a;b;x]).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation var:=(unary TVar).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation is_lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation sat:=ArithmeticCopiedLambdaOrigin.selected.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Theorem selected G Q n D F T k x A b X (M:derives G (conditions Q))(T0:derives G (ty Q n D F T))
 (H:derives G (Not (is_lambda F)))(S:derives G (sub Q k x F (lam A b)))
 (use:sat G (syntax_bound Q)(syntax_table Q) k x F A b X):derives G X.
Proof.
 eapply (ArithmeticTypedHeadCases.cases G Q n D F T X M T0).
 - intros J f isvar c m e;pose proof (m _ (original_model _ _ M)) as raw;rewrite model_rename in raw.
   pose proof (m _ S) as subst;rewrite fact_rename in subst;cbn [map] in subst;rewrite ArithmeticBinaryConstructors.binary_rename in subst.
   assert (sr:derives J (sub (rename_parameters f Q)(rn f k)(rn f x)(unary (ArithmeticScopeConstructors.leaf_tag isvar) c)(lam (rn f A)(rn f b)))) by (eapply ArithmeticFactTransport.transport;[|exact subst];eqs).
   destruct isvar.
   + eapply (ArithmeticRankedSubstitutionVariable.view J (rn f(syntax_bound Q))(rn f(syntax_table Q))(rn f k)(rn f x) c (lam (rn f A)(rn f b)) _ raw sr).
     * intros K g name mg bad;rewrite ArithmeticBinaryConstructors.binary_rename in bad;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
     * intros K g mg num hit;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in hit;rewrite !ArithmeticEquality.rename_term_comp in num.
       pose proof (mg _ e) as eq;change (derives K (Eq (rn g(rn f F))(rn g(var c)))) in eq;rewrite ArithmeticEquality.rename_term_comp,ArithmeticArgumentPruning.unary_rename in eq.
       exact (use K (fun i=>g(f i))(rn g c)(join _ _ _ _ _ m mg) eq num hit).
   + apply false_elim;pose proof (ArithmeticOperationLeaves.substitution_sort_value _ _ _ _ _ _ _ _ raw sr) as bad;eapply ArithmeticTreeDeductions.unary_distinct;[|exact bad];discriminate.
 - intros J f kind C V m e;pose proof (m _ (original_model _ _ M)) as raw;rewrite model_rename in raw.
   pose proof (m _ S) as subst;rewrite fact_rename in subst;cbn [map] in subst;rewrite ArithmeticBinaryConstructors.binary_rename in subst.
   assert (sr:derives J (sub (rename_parameters f Q)(rn f k)(rn f x)(binary (ArithmeticBinaryConstructors.tag kind) C V)(lam (rn f A)(rn f b)))) by (eapply ArithmeticFactTransport.transport;[|exact subst];eqs).
   apply false_elim;destruct kind.
   + eapply (ArithmeticCopiedLambdaOrigin.impossible_node _ ArithmeticBinaryConstructors.PiNode);[discriminate|exact raw|exact sr].
   + pose proof (m _ H) as no;change (derives J (Not (rename_formula f(is_lambda F)))) in no;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in no;eapply imp_elim;[exact no|apply (ArithmeticNeutralTraceSteps.lambda_equal _ C V),symmetry;exact e].
   + eapply (ArithmeticCopiedLambdaOrigin.impossible_node _ ArithmeticBinaryConstructors.AppNode);[discriminate|exact raw|exact sr].
Qed.
End ArithmeticCapturedSelectedHead.
Print Assumptions ArithmeticCapturedSelectedHead.selected.
