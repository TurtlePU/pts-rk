(** Price source-classifier normality before choosing a binder horizon.
    The induction table remains the original typing table.  Its facts and
    their classifier normality are placed in this fixed, larger carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticTypingNormality ArithmeticRelativeModelCarrier ArithmeticFusedZeroSelection.
Module ArithmeticFusedFutureSourceReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Definition visible P:=Add (normal_bound P) (syntax_bound P).
Definition bound P:=ArithmeticFusedZeroSelection.sum [syntax_bound P;normal_bound P;
 ArithmeticScopeCarrier.scope_limit (visible P);ArithmeticNormalCallBounds.both_head (visible P) (visible P)].
Lemma bound_ren P f:rename_term f (bound P)=bound (rename_parameters f P).
Proof. unfold bound,visible,ArithmeticFusedZeroSelection.sum;cbn [fold_right rename_term];
 rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename;reflexivity. Qed.
Definition syntax G P:derives G (Le (syntax_bound P) (bound P)).
Proof. unfold bound;ArithmeticFusedZeroSelection.pick. Defined.
Definition normal G P:derives G (Le (normal_bound P) (bound P)).
Proof. unfold bound;ArithmeticFusedZeroSelection.pick. Defined.
Definition scope G P:derives G (Le (ArithmeticScopeCarrier.scope_limit (visible P)) (bound P)).
Proof. unfold bound;ArithmeticFusedZeroSelection.pick. Defined.
Definition classifier G P:derives G (Le (ArithmeticNormalCallBounds.both_head (visible P) (visible P)) (bound P)).
Proof. unfold bound;ArithmeticFusedZeroSelection.pick. Defined.
Definition models P R T:=And (ArithmeticCheckerFacts.model (bound P) R (Succ (bound P)))
 (ArithmeticNormalizedFacts.model (bound P) R (Succ (bound P)) T (Succ (bound P))).
Lemma models_ren P R T f:rename_formula f (models P R T)=models (rename_parameters f P) (rename_term f R) (rename_term f T).
Proof. unfold models;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticNormalizedFacts.model_rename,bound_ren;reflexivity. Qed.
Definition original G P R T op xs (mp:derives G (conditions P)) (mt:derives G (models P R T))
 (f:derives G (ArithmeticNormalizedFacts.fact (normal_table P) (Succ (normal_bound P)) op xs)):
 derives G (ArithmeticNormalizedFacts.fact T (Succ (bound P)) op xs).
Proof.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [apply normal|apply syntax|exact (original_model _ _ mp)|exact (and_left _ _ _ mt)|
 exact (normal_model _ _ mp)|exact (and_right _ _ _ mt)|exact f].
Defined.
Definition type_normal G P R T k C t A (mp:derives G (conditions P)) (mt:derives G (models P R T))
 (ty:derives G (ArithmeticTypedEnvironmentSyntax.typing P k C t A)):
 derives G (ArithmeticNormalizedFacts.fact T (Succ (bound P)) ArithmeticNormalizedProgram.Normal [k;A]).
Proof.
 eapply ArithmeticTypingNormality.type_normal;
 [apply scope|apply classifier|exact (original_model _ _ mp)|exact (and_left _ _ _ mt)|
 exact (normal_model _ _ mp)|exact (and_right _ _ _ mt)|exact ty].
Defined.
End ArithmeticFusedFutureSourceReserve.
Print Assumptions ArithmeticFusedFutureSourceReserve.original.
Print Assumptions ArithmeticFusedFutureSourceReserve.type_normal.
