(** Project the source types and their grades from normalized typed binders
    before projecting the two actual substitution/readback rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticBetaProductTyping ArithmeticLambdaClassifierComponents ArithmeticTypedSourceProductTyping
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Module ArithmeticCapturedBinderSources.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q)) op xs).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation comp:=ArithmeticTypedSourceProductTyping.components.
Local Abbreviation source:=ArithmeticLambdaClassifierComponents.source.
Definition product_fields Q n D A B T c cv a av b bv:=And (Eq T(srt c))(And (raw Q Natural [c;cv])(comp Q n D A B cv a av b bv)).
Definition lambda_fields Q n D A b T C cv ca av cb bv:=And (Eq T(pi A C))(source Q n D A b C cv ca av cb bv).
Lemma product_ren Q n D A B T c cv a av b bv f:rename_formula f (product_fields Q n D A B T c cv a av b bv)=
 product_fields (rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T)(rn f c)(rn f cv)(rn f a)(rn f av)(rn f b)(rn f bv).
Proof. unfold product_fields;cbn [rename_formula];rewrite ArithmeticArgumentPruning.unary_rename,fact_rename,ArithmeticTypedSourceProductTyping.components_rename;reflexivity. Qed.
Lemma lambda_ren Q n D A b T C cv ca av cb bv f:rename_formula f (lambda_fields Q n D A b T C cv ca av cb bv)=
 lambda_fields (rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f b)(rn f T)(rn f C)(rn f cv)(rn f ca)(rn f av)(rn f cb)(rn f bv).
Proof. unfold lambda_fields;cbn [rename_formula];rewrite ArithmeticBinaryConstructors.binary_rename,ArithmeticLambdaClassifierComponents.source_ren;reflexivity. Qed.
Theorem product G Q n D A B T X (M:derives G (conditions Q))(N:derives G (nf Q n (pi A B)))(V:derives G (ty Q n D (pi A B) T))
 (use:forall J f c cv a av b bv,move G J f->derives J (product_fields (rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T) c cv a av b bv)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticBetaProductTyping.sort G Q n D A B T X M V).
 intros J f c cv m eq num;pose proof (m _ M) as mq;rewrite conditions_rename in mq;pose proof (m _ N) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0;
 pose proof (m _ V) as tv;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tv.
 eapply (ArithmeticBetaProductTyping.at_sort J (rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f B)(rn f T) c cv _ mq nf0 tv eq num).
 intros K g a av b bv mg types;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mg _ eq) as e;cbn [rename_formula] in e;rewrite ArithmeticEquality.rename_term_comp,ArithmeticArgumentPruning.unary_rename in e.
 pose proof (mg _ num) as nv;rewrite fact_rename in nv;rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in types.
 eapply (use K (fun i=>g(f i))(rn g c)(rn g cv) a av b bv (join _ _ _ _ _ m mg));apply and_intro;[exact e|apply and_intro;[|exact types]].
 change (derives K (raw (rename_parameters g(rename_parameters f Q)) Natural [rn g c;rn g cv])) in nv;rewrite ArithmeticCapturedBetaEndpoint.model_comp in nv;exact nv.
Qed.
Theorem lambda G Q n D A b T c cv X (M:derives G (conditions Q))(N:derives G (nf Q n (lam A b)))(V:derives G (ty Q n D (lam A b) T))
 (NT:derives G (nf Q n T))(CT:derives G (ty Q n D T (srt c)))(NC:derives G (raw Q Natural [c;cv]))
 (use:forall J f C ca av cb bv,move G J f->derives J (lambda_fields (rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f b)(rn f T) C (rn f cv) ca av cb bv)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticLambdaClassifierComponents.choose G Q n D A b T X M N V).
 intros J f C m eq;pose proof (m _ M) as mq;rewrite conditions_rename in mq.
 pose proof (m _ N) as nf0;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticBinaryConstructors.binary_rename in nf0;
 pose proof (m _ V) as tv;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in tv.
 pose proof (m _ NT) as nt;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nt;
 pose proof (m _ CT) as ct;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in ct;pose proof (m _ NC) as nc;rewrite fact_rename in nc.
 eapply (ArithmeticLambdaClassifierComponents.at_product J (rename_parameters f Q)(rn f n)(rn f D)(rn f A)(rn f b)(rn f T) C (rn f c)(rn f cv) _ mq nf0 tv nt ct nc eq).
 intros K g ca av cb bv mg parts;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (mg _ eq) as e;cbn [rename_formula] in e;rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticEquality.rename_term_comp in e.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp,!ArithmeticEquality.rename_term_comp in parts.
 eapply (use K (fun i=>g(f i))(rn g C) ca av cb bv (join _ _ _ _ _ m mg));apply and_intro;[exact e|exact parts].
Qed.
End ArithmeticCapturedBinderSources.
Print Assumptions ArithmeticCapturedBinderSources.product.
Print Assumptions ArithmeticCapturedBinderSources.lambda.
