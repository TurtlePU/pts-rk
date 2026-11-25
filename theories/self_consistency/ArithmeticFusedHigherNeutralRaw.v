(** Substituting a typed normal non-lambda into the normal lambda body
    yields an ordinary checker substitution whose returned term is normal. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticDiscreteOrder ArithmeticNormalizedProgram
 ArithmeticSingleModelSelection ArithmeticTypedSingleSetup ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentCarriers
 ArithmeticFusedRankOneBeta ArithmeticFusedWorkerStep ArithmeticFusedZeroFrameWitnesses ArithmeticFusedOuterSourceSelect ArithmeticSourceBinderOffsets
 ArithmeticTypedEnvironmentSyntax ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticWorkerBodyZeroOutputs ArithmeticHereditaryProgram
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFormulaActions ArithmeticOrderDeductions.
Module ArithmeticFusedHigherNeutralRaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation guarded:=ArithmeticGuardedArgumentEndpoint.input. Local Abbreviation size:=ArithmeticGuardedArgumentSelection.size. Local Abbreviation funded:=ArithmeticGuardedArgumentSelection.funded.
Local Abbreviation raw N U b x:=(ArithmeticCheckerFacts.fact (syntax_table N)(Succ (syntax_bound N)) Substitute [Zero;U;b;x]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition point N n U b x:=And (raw N U b x)(nf N n x).
Definition result N n U b:=BEx (normal_bound N)(point (rename_parameters S N)(shift_term n)(shift_term U)(shift_term b)(Var 0)).
Lemma point_ren N n U b x f:rename_formula f (point N n U b x)=point (rename_parameters f N)(rn f n)(rn f U)(rn f b)(rn f x).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticCheckerFacts.fact_rename,ArithmeticHereditaryNormalSyntax.normal_rename;reflexivity. Qed.
Lemma result_ren N n U b f:rename_formula f (result N n U b)=result (rename_parameters f N)(rn f n)(rn f U)(rn f b).
Proof. unfold result,BEx;cbn [rename_formula rename_term];rewrite point_ren,parameters_shift,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Definition intro G N n U b x (op:derives G (raw N U b x))(norm:derives G (nf N n x)):derives G (result N n U b).
Proof. apply (ex_intro _ _ x);unfold inst,point;cbn [subst_formula subst_term replace_zero];rewrite !instantiate_shift_term,ArithmeticCheckerFacts.fact_subst,ArithmeticHereditaryNormalSyntax.normal_subst,
 parameters_inst;cbn [map subst_term replace_zero];rewrite !instantiate_shift_term. apply and_intro.
 - apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;x] 1 norm).
 - apply and_intro;[|exact norm]. change (derives G (ArithmeticCheckerFacts.fact (subst_term (replace_zero x)(shift_term (syntax_table N)))
 (Succ(subst_term (replace_zero x)(shift_term (syntax_bound N)))) Substitute [Zero;U;b;x])). rewrite !instantiate_shift_term;exact op. Defined.
Definition from_worker G N A n D t C U amt base (mn:derives G (conditions N))
 (r:derives G (ArithmeticWorkerBodyZeroOutputs.data (syntax_bound N)(syntax_table N)base n t U))
 (out:derives G (ArithmeticFusedWorkerStep.completed N amt Zero n D A t C U)):derives G (result N n U t).
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 2);[|exact out];unfold ArithmeticQuantifierBlocks.raise;rewrite result_ren.
 match goal with |-derives (?F::?K) _=>pose (move:=ArithmeticFusedZeroFrameWitnesses.raised 2 amt G F);pose (row:=here K F) end.
 pose proof (move _ mn) as model;rewrite conditions_rename in model. pose proof (move _ r) as bounds;rewrite ArithmeticWorkerBodyZeroOutputs.data_rename in bounds.
 eapply (intro _ _ _ _ _ (Var 1));[|field row].
 eapply ArithmeticWorkerBodyZeroOutputs.original_fact;[apply and_intro;[exact (original_model _ _ model)|exact (worker_model _ _ model)]|exact bounds|field row].
Defined.
Definition at_destination G P N n D A U a av t C c (mp:derives G (conditions P))(mn:derives G (conditions N))
 (cash:derives G (funded N (size P n D A t C U c)))(original:derives G (guarded P n D A U a av t C c)):derives G (result N n U t).
Proof.
 eapply (ArithmeticSingleModelSelection.choose_at G P);[exact mp|];intros J f R V IR IV IT IU IA tags move selected.
 pose proof (move _ cash) as f1;rewrite ArithmeticGuardedArgumentSelection.funded_ren,ArithmeticGuardedArgumentSelection.size_ren in f1.
 pose proof (move _ original) as o1;rewrite ArithmeticGuardedArgumentEndpoint.input_ren in o1. pose proof (move _ mn) as m1;rewrite conditions_rename in m1.
 pose (r:=ArithmeticGuardedArgumentEndpoint.workers J _ (rename_parameters f N)(rn f n)(rn f D)(rn f A)(rn f U)(rn f a)(rn f av)(rn f t)(rn f C)(rn f c)
 selected m1 ltac:(eapply ArithmeticGuardedArgumentSelection.spend;rewrite ArithmeticGuardedArgumentSelection.independent;exact f1) o1).
 rewrite result_ren;eapply from_worker;[exact m1|field r|field r].
Defined.
Definition guarded_input G P n D A U a av t C c (src:derives G (arg P n D U A a av))(rows:derives G (work true P n D A t C c))(neutral:derives G (Not (lam U))):derives G (guarded P n D A U a av t C c).
Proof.
 apply and_intro;[field src|apply and_intro;[exact (and_left _ _ _ src)|apply and_intro;[field src|apply and_intro]]].
 - apply imp_intro,false_elim;eapply imp_elim;[apply under;exact neutral|apply here].
 - apply and_intro;[apply and_intro;field rows|exact (and_left _ _ _ rows)].
Defined.
Definition run G P n D A U a av t C c X (mp:derives G (conditions P))(source:derives G (arg P n D U A a av))
 (rows:derives G (work true P n D A t C c))(neutral:derives G (Not (lam U)))
 (use:forall J f N,mv G J f->derives J (conditions N)->derives J (result N (rn f n)(rn f U)(rn f t))->derives J (rename_formula f X)):
 derives G X.
Proof.
 pose (orig:=guarded_input G P n D A U a av t C c source rows neutral).
 eapply (ArithmeticSourceModelWitnesses.with_model G (size P n D A t C U c));intros J f R F T E move _ _ _ _ m.
 eapply (use J f _ move);[exact m|]. pose proof (move _ mp) as m1;rewrite conditions_rename in m1.
 pose proof (move _ orig) as o1;rewrite ArithmeticGuardedArgumentEndpoint.input_ren in o1.
 eapply at_destination;[exact m1|exact m| |exact o1].
 rewrite <-ArithmeticGuardedArgumentSelection.size_ren;apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply and_intro;[apply ArithmeticOrderDeductions.reflexive|apply ArithmeticTypedModelSyntax.normal_cover]].
Defined.
End ArithmeticFusedHigherNeutralRaw.
Print Assumptions ArithmeticFusedHigherNeutralRaw.run.
