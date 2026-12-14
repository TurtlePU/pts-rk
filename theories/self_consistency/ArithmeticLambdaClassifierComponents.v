(** A normal typed lambda determines its product classifier, both original
    component grades and the typed normal body in the literal extension. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSpineOrigin ArithmeticBetaProductTyping ArithmeticTypedSourceProductTyping ArithmeticFusedZeroHead ArithmeticTypedLambdaBody ArithmeticFactTransport
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
Module ArithmeticLambdaClassifierComponents.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation Pi:=(binary TPi).
Local Abbreviation Lam:=(binary TLam).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw P op xs:=(fact (syntax_table P)(Succ(syntax_bound P)) op xs).
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Definition source P n D A body C cv a av b bv:=And (comp P n D A C cv a av b bv)
 (And (typing P (Succ n)(extend D A) body C) (normal P (Succ n) body)).
Lemma source_ren P n D A body C cv a av b bv f:rename_formula f (source P n D A body C cv a av b bv)=
 source (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f body)(rn f C)(rn f cv)(rn f a)(rn f av)(rn f b)(rn f bv).
Proof. unfold source;cbn [rename_formula];rewrite ArithmeticTypedSourceProductTyping.components_rename,typing_rename,normal_rename,binary_rename;reflexivity. Qed.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition at_product G P n D A body T C c cv X (M:derives G (conditions P)) (N:derives G (normal P n (Lam A body))) (V:derives G (typing P n D (Lam A body) T))
 (NT:derives G (normal P n T)) (ST:derives G (typing P n D T (srt c))) (NC:derives G (raw P Natural [c;cv])) (E:derives G (Eq T (Pi A C)))
 (use:forall J f a av b bv,ext G J f->derives J (source (rename_parameters f P)(rn f n)(rn f D)(rn f A)(rn f body)(rn f C)(rn f cv) a av b bv)->derives J (rename_formula f X)):derives G X.
Proof.
 assert (vp:derives G (typing P n D (Lam A body)(Pi A C))) by (eapply ArithmeticFactTransport.transport;[|exact V];eqs).
 assert (np:derives G (normal P n (Pi A C))) by (eapply ArithmeticFactTransport.transport;[|exact NT];eqs).
 assert (sp:derives G (typing P n D (Pi A C)(srt c))) by (eapply ArithmeticFactTransport.transport;[|exact ST];eqs).
 pose proof (ArithmeticFusedZeroHead.first _ P LamNode _ _ _ M N) as na;pose proof (ArithmeticFusedZeroHead.second _ P LamNode _ _ _ M N) as nb.
 pose proof (and_right _ _ _ (ArithmeticTypedLambdaBody.body _ _ _ _ _ n D A body A C (normal_model _ _ M) na vp)) as tb.
 eapply (ArithmeticBetaProductTyping.at_sort _ P n D A C (srt c) c cv);[exact M|exact np|exact sp|apply eq_reflexivity|exact NC|].
 intros J f a av b bv m cc;eapply (use _ _ a av b bv m);apply and_intro;[exact cc|apply and_intro].
 - pose proof (m _ tb) as z;change (derives J (rename_formula f (typing P (Succ n)(extend D A) body C))) in z;rewrite typing_rename,binary_rename in z;exact z.
 - pose proof (m _ nb) as z;change (derives J (rename_formula f (normal P (Succ n) body))) in z;rewrite normal_rename in z;exact z.
Qed.
Definition choose G P n D A body T X (M:derives G (conditions P)) (N:derives G (normal P n (Lam A body))) (V:derives G (typing P n D (Lam A body) T))
 (use:forall J f C,ext G J f->derives J (Eq (rn f T)(Pi (rn f A) C))->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticFusedSpineOrigin.classifier G P n D A body T M V N)|].
 match goal with |-derives (?U::?K) _=>eapply (use _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G U));eapply and_right;apply here end.
Qed.
End ArithmeticLambdaClassifierComponents.
Print Assumptions ArithmeticLambdaClassifierComponents.at_product.
Print Assumptions ArithmeticLambdaClassifierComponents.choose.
