(** Quote the guarded price using only its two source carriers and seven data
    fields. Any assignments to the other source model fields give the same price. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentBounds ArithmeticGuardedArgumentCarriers ArithmeticGuardedPriceActions
 ArithmeticTypedSingleSetup ArithmeticTypedSingleModelLimits ArithmeticTypedLiftSetup ArithmeticIdentityReplaceSetup ArithmeticTypedLiftModelLimits ArithmeticTypedLiftModelActions
 ArithmeticFusedZeroSelection ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticScopeCarrier ArithmeticSubstitutionModelRecovery ArithmeticTermTowerBounds ArithmeticFusedRankOneBeta ArithmeticTypedVariable.
Module ArithmeticGuardedPriceTemplate.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation ins:=ArithmeticTypedSingleModelLimits.instance.
Local Abbreviation single P:=(ins P Zero Zero Zero Zero Zero Zero Zero (fun _=>Zero)).
Local Abbreviation Y:=ArithmeticTypedSingleSetup.new_source.
Local Abbreviation T:=ArithmeticTypedSingleSetup.target.
Local Abbreviation same:=ArithmeticGuardedArgumentBounds.same.
Local Abbreviation size:=ArithmeticGuardedArgumentSelection.size.
Definition skeleton s n:=HereditaryNormalParameters s n Zero Zero Zero Zero Zero Zero.
Definition bare P:=skeleton (syntax_bound P)(normal_bound P).
Lemma younger P:same (Y(single P))(Y(single (bare P))).
Proof. apply ArithmeticGuardedArgumentBounds.instance;reflexivity. Qed.
Lemma output P:same (T(single P))(T(single (bare P))).
Proof. apply ArithmeticGuardedArgumentBounds.instance;reflexivity. Qed.
Lemma budget_same H J n D A t C U c (SY:same (Y H)(Y J))(ST:same (T H)(T J))
 (SX:syntax_bound (ArithmeticTypedSingleSetup.source H)=syntax_bound (ArithmeticTypedSingleSetup.source J))
 (NX:normal_bound (ArithmeticTypedSingleSetup.source H)=normal_bound (ArithmeticTypedSingleSetup.source J)):
 ArithmeticGuardedArgumentCarriers.budget H n D A t C U c=ArithmeticGuardedArgumentCarriers.budget J n D A t C U c.
Proof. unfold ArithmeticGuardedArgumentCarriers.budget;rewrite !(ArithmeticGuardedArgumentBounds.expense _ _ _ _ SY ST),SX,NX;reflexivity. Qed.
Lemma bare_price P n D A t C U c:size P n D A t C U c=size (bare P) n D A t C U c.
Proof. exact (budget_same (single P)(single (bare P)) n D A t C U c (younger P)(output P) eq_refl eq_refl). Qed.
Lemma instance_subst P R N IR IV IT IU IA a f:ArithmeticTypedSingleSetup.subst_parameters f (ins P R N IR IV IT IU IA a)=
 ins (subst_parameters f P)(subst_term f R)(subst_term f N)(subst_term f IR)(subst_term f IV)(subst_term f IT)(subst_term f IU)(subst_term f IA)(fun i=>subst_term f (a i)).
Proof.
 change (ArithmeticTypedSingleSetup.TypedSingleParameters
 (ArithmeticTypedLiftSetup.subst_parameters f (ArithmeticTypedLiftModelLimits.instance P (ArithmeticTypedSingleModelLimits.template P) a))
 (ArithmeticIdentityReplaceSetup.subst_parameters f (ArithmeticTypedSingleModelLimits.identity_instance P IR IV IT IU IA)) (subst_term f R)(subst_term f N)
 = ins (subst_parameters f P)(subst_term f R)(subst_term f N)(subst_term f IR)(subst_term f IV)(subst_term f IT)(subst_term f IU)(subst_term f IA)(fun i=>subst_term f (a i))).
 rewrite ArithmeticTypedLiftModelActions.instance_subst,ArithmeticTypedSingleModelLimits.template_subst,ArithmeticTypedSingleModelLimits.identity_instance_subst;reflexivity. Qed.

Lemma budget_sub H n D A t C U c f:subst_term f (ArithmeticGuardedArgumentCarriers.budget H n D A t C U c)=ArithmeticGuardedArgumentCarriers.budget (ArithmeticTypedSingleSetup.subst_parameters f H)(subst_term f n)(subst_term f D)(subst_term f A)(subst_term f t)(subst_term f C)(subst_term f U)(subst_term f c).
Proof. unfold ArithmeticGuardedArgumentCarriers.budget;cbn [ArithmeticFusedZeroSelection.sum fold_right subst_term].
 rewrite !ArithmeticGuardedPriceActions.expense_sub,ArithmeticTypedVariable.unary_subst,ArithmeticSubstitutionModelRecovery.size_subst,ArithmeticScopeCarrier.scope_limit_subst;reflexivity. Qed.
Lemma size_sub P n D A t C U c f:subst_term f (size P n D A t C U c)=size (subst_parameters f P)(subst_term f n)(subst_term f D)(subst_term f A)(subst_term f t)(subst_term f C)(subst_term f U)(subst_term f c).
Proof. unfold size;rewrite budget_sub,instance_subst;reflexivity. Qed.
Definition quote:=size (skeleton (Var 0)(Var 1))(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8).
Definition fields P n D A t C U c i:=nth i [syntax_bound P;normal_bound P;n;D;A;t;C;U;c] Zero.
Lemma instantiate P n D A t C U c:subst_term (fields P n D A t C U c) quote=size P n D A t C U c.
Proof. unfold quote;rewrite size_sub;symmetry;apply bare_price. Qed.
Theorem bound G P n D A t C U c v (B:forall i,derives G (Le (fields P n D A t C U c i) v)):
 derives G (Le (size P n D A t C U c)(iterate (height quote) v)).
Proof. rewrite <-instantiate;exact (expression_bound quote G (fields P n D A t C U c) v B). Qed.
End ArithmeticGuardedPriceTemplate.
Print Assumptions ArithmeticGuardedPriceTemplate.bound.
