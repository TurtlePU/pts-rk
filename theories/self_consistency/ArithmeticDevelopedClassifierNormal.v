(** Recover an original classifier's normality directly in the already
    funded captured checker, independently of the constructor of its subject. *)
From Stdlib Require Import Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingNormality ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice ArithmeticFusedPathDeclarationSquarePrice.
Module ArithmeticDevelopedClassifierNormal.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation small:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Definition scope N B:=ArithmeticScopeCarrier.scope_limit(Add N B).
Definition head N B:=ArithmeticNormalCallBounds.both_head(Add N B)(Add N B).
Lemma scope_sub N B f:subst_term f(scope N B)=scope(subst_term f N)(subst_term f B).
Proof. unfold scope;rewrite ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma head_sub N B f:subst_term f(head N B)=head(subst_term f N)(subst_term f B).
Proof. unfold head;rewrite ArithmeticNormalCallBounds.both_subst;reflexivity. Qed.
Local Opaque iterate.
Theorem fixed G Q Z v n C t T (mq:derives G(conditions Q))(mz:derives G(conditions Z))(b:derives G(small Q v))(w:derives G(radius v Z))(source:derives G(ty Q n C t T)):derives G(nf Z n T).
Proof.
 eapply ArithmeticTypingNormality.type_normal;[| |exact(original_model _ _ mq)|exact(original_model _ _ mz)|exact(normal_model _ _ mq)|exact(normal_model _ _ mz)|exact source].
 - eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two scope _ scope_sub eq_refl G (normal_bound Q)(syntax_bound Q)v(and_right _ _ _ b)(and_left _ _ _ b))|].
   eapply transitive;[apply(height_monotone _ 3413);vm_compute;lia|exact(and_left _ _ _ w)].
 - eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two head _ head_sub eq_refl G (normal_bound Q)(syntax_bound Q)v(and_right _ _ _ b)(and_left _ _ _ b))|].
   eapply transitive;[apply(height_monotone _ 3413);vm_compute;lia|exact(and_right _ _ _ w)].
Qed.
End ArithmeticDevelopedClassifierNormal.
Print Assumptions ArithmeticDevelopedClassifierNormal.fixed.
