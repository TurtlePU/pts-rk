(** Exact additive path composition, shared by head-path append and standard
    prepend. One actual bounded count induction serves both fixed-table cases. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticCallBounds ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardBounds ArithmeticStandardPrependCore ArithmeticStandardPrepend
 ArithmeticHeadPathCompositionSyntax.
Module ArithmeticHeadPathComposition.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation
 ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticHeadPathCompositionSyntax.ArithmeticHeadPathCompositionSyntax.
Definition continuation_model (standard:bool) N T V H W S:=if standard
 then ArithmeticStandardProgram.model W H (Succ V) S else ArithmeticHeadPathProgram.model W T (Succ N) S.
Lemma continuation_model_bounded standard N T V H W S : bounded (continuation_model standard N T V H W S).
Proof. destruct standard;[apply ArithmeticStandardProgram.model_bounded|apply ArithmeticHeadPathProgram.model_bounded]. Qed.
Lemma continuation_model_rename standard N T V H W S f : rename_formula f (continuation_model standard N T V H W S)=
 continuation_model standard (rename_term f N) (rename_term f T) (rename_term f V) (rename_term f H) (rename_term f W) (rename_term f S).
Proof. destruct standard;[apply ArithmeticStandardProgram.model_rename|apply ArithmeticHeadPathProgram.model_rename]. Qed.
Lemma continuation_model_subst standard N T V H W S f : subst_formula f (continuation_model standard N T V H W S)=
 continuation_model standard (subst_term f N) (subst_term f T) (subst_term f V) (subst_term f H) (subst_term f W) (subst_term f S).
Proof. destruct standard;[apply ArithmeticStandardProgram.model_subst|apply ArithmeticHeadPathProgram.model_subst]. Qed.
Definition count_growth G i j k (EJ:derives G (Eq (Succ i) j)) : derives G (Eq (Succ (Add i k)) (Add j k)).
Proof. eapply transitivity;[apply symmetry,left_successor|apply addition;[exact EJ|apply eq_reflexivity]]. Defined.
Definition advance G standard N T V H W S n t w u j v
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (continuation_model standard N T V H W S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;u]))
 (BC:derives G (Le (Succ j) N)) (BV:derives G (Le v N))
 (HF:derives G (ArithmeticStandardProgram.fact W S n u j v)) : derives G (ArithmeticStandardProgram.fact W S n t (Succ j) v).
Proof.
 destruct standard.
 - exact (ArithmeticStandardPrepend.one_step G N T V H W S n t w u j v MH MS CV CW HW BC BV HF).
 - exact (ArithmeticStandardPrependCore.path_step G N T W S n t w u j v MS CW HW HF BC BV).
Defined.
Definition identity_branch G N T V H W S n t j u k v
 (HF:derives G (ArithmeticStandardProgram.fact W S n u k v)) :
 branch ArithmeticHeadPathProgram.identity_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (ArithmeticStandardProgram.fact W S n t (Add j k) v).
Proof.
 pose proof (push 2 V G _ HF) as PF;unfold raise in PF;rewrite ArithmeticStandardProgram.fact_rename in PF.
 unfold branch,raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 3 eq_refl (here _ _)) as EU
 end.
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity| | |apply eq_reflexivity|apply under;exact PF].
 - eapply transitivity;[apply symmetry;exact EU|exact ET].
 - eapply transitivity;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply addition;[exact EJ|apply eq_reflexivity]].
Defined.
Definition step_branch G standard N T V H W S n t j u k v
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (continuation_model standard N T V H W S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (before (property N V H W S) j))
 (HF:derives G (ArithmeticStandardProgram.fact W S n u k v))
 (BC:derives G (Le (Add j k) N)) (BV:derives G (Le v N)) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (ArithmeticStandardProgram.fact W S n t (Add j k) v).
Proof.
 pose proof (push 6 V G _ MH) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term] in PM.
 pose proof (push 6 V G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite continuation_model_rename in PS;cbn [rename_term] in PS.
 pose proof (push 6 V G _ CV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite ArithmeticStandardBounds.limit_rename in PV;cbn [rename_term] in PV.
 pose proof (push 6 V G _ CW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite ArithmeticStandardBounds.limit_rename in PW;cbn [rename_term] in PW.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term] in PP.
 pose proof (push 6 V G _ HF) as PF;unfold raise in PF;cbn [rename_formula] in PF;rewrite ArithmeticStandardProgram.fact_rename in PF;cbn [rename_term] in PF.
 pose proof (push 6 V G _ BC) as PC;unfold raise in PC;cbn [rename_formula] in PC;cbn [rename_term] in PC.
 pose proof (push 6 V G _ BV) as PB;unfold raise in PB;cbn [rename_formula] in PB;cbn [rename_term] in PB.
 unfold branch,raise;rewrite ArithmeticStandardProgram.fact_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as EN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as ET;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as EJ;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as EU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 match goal with |-derives ?C _=>assert (COUNT:derives C (Le (Succ (Add (Var 2) (up 6 k))) (up 6 N))) end.
 { eapply left_equality;[apply symmetry,count_growth;exact EJ|apply under;exact PC]. }
 eapply ArithmeticStandardBounds.transport;[apply eq_reflexivity|apply eq_reflexivity|apply count_growth;exact EJ|apply eq_reflexivity|].
 eapply advance;[apply under;exact PM|apply under;exact PS|apply under;exact PV|apply under;exact PW| |exact COUNT|apply under;exact PB|].
 - eapply ArithmeticFactTransport.transport;[|exact WEAK].
   split;[exact EN|split;[exact ET|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply use_at.
   + eapply prior_value;[apply under;exact PP|eapply right_equality;[exact EJ|apply reflexive]].
   + eapply ArithmeticFactTransport.transport;[|exact PATH].
     split;[exact EN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EU|exact tt]]]].
   + apply under;exact PF.
   + apply forget_successor;exact COUNT.
   + apply under;exact PB.
Defined.
Definition point_step G standard N T V H W S j n t u k v
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (continuation_model standard N T V H W S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (before (property N V H W S) j))
 (HPATH:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HF:derives G (ArithmeticStandardProgram.fact W S n u k v))
 (BC:derives G (Le (Add j k) N)) (BV:derives G (Le v N)) :
 derives G (ArithmeticStandardProgram.fact W S n t (Add j k) v).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HPATH].
 split;[eapply identity_branch;exact HF|].
 split;[eapply step_branch;eassumption|exact tt].
Defined.
Definition at_step G standard N T V H W S j
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (continuation_model standard N T V H W S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (before (property N V H W S) j)) : derives G (at_code N V H W S j).
Proof.
 pose proof (push 5 (Add V W) G _ MH) as PM;unfold raise in PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term] in PM.
 pose proof (push 5 (Add V W) G _ MS) as PS;unfold raise in PS;cbn [rename_formula] in PS;rewrite continuation_model_rename in PS;cbn [rename_term] in PS.
 pose proof (push 5 (Add V W) G _ CV) as PV;unfold raise in PV;cbn [rename_formula] in PV;rewrite ArithmeticStandardBounds.limit_rename in PV;cbn [rename_term] in PV.
 pose proof (push 5 (Add V W) G _ CW) as PW;unfold raise in PW;cbn [rename_formula] in PW;rewrite ArithmeticStandardBounds.limit_rename in PW;cbn [rename_term] in PW.
 pose proof (push 5 (Add V W) G _ HP) as PP;unfold raise in PP;cbn [rename_formula] in PP;rewrite before_rename,property_rename in PP;cbn [rename_term] in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PS|relax PV|relax PW|relax PP|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
Definition all_composed G standard N T V H W S
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (continuation_model standard N T V H W S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W)) : derives G (All (property N V H W S)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MH) as PM;cbn [rename_formula] in PM;rewrite ArithmeticHeadPathProgram.model_rename in PM;cbn [rename_term] in PM.
 pose proof (renaming _ _ Datatypes.S MS) as PS;cbn [rename_formula] in PS;rewrite continuation_model_rename in PS;cbn [rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S CV) as PV;cbn [rename_formula] in PV;rewrite ArithmeticStandardBounds.limit_rename in PV;cbn [rename_term] in PV.
 pose proof (renaming _ _ Datatypes.S CW) as PW;cbn [rename_formula] in PW;rewrite ArithmeticStandardBounds.limit_rename in PW;cbn [rename_term] in PW.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PM|apply under;exact PS|apply under;exact PV|apply under;exact PW|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property N V H W S)) end;apply here.
Defined.
Definition compose G standard N T V H W S j n t u k v
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (continuation_model standard N T V H W S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HF:derives G (ArithmeticStandardProgram.fact W S n u k v))
 (BC:derives G (Le (Add j k) N)) (BV:derives G (Le v N)) :
 derives G (ArithmeticStandardProgram.fact W S n t (Add j k) v).
Proof.
 pose proof (all_elim G _ j (all_composed G standard N T V H W S MH MS CV CW)) as K;rewrite property_inst in K.
 exact (use_at G N V H W S j n t u k v K HP HF BC BV).
Defined.
Definition append G N T V H W S j n t u k v
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticHeadPathProgram.model W T (Succ N) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HF:derives G (ArithmeticHeadPathProgram.fact W S n u k v))
 (BC:derives G (Le (Add j k) N)) (BV:derives G (Le v N)) :
 derives G (ArithmeticHeadPathProgram.fact W S n t (Add j k) v):=
 compose G false N T V H W S j n t u k v MH MS CV CW HP HF BC BV.
Definition prepend G N T V H W S j n t u k v
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (MS:derives G (ArithmeticStandardProgram.model W H (Succ V) S))
 (CV:derives G (Le (ArithmeticStandardBounds.limit N) V))
 (CW:derives G (Le (ArithmeticStandardBounds.limit N) W))
 (HP:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HF:derives G (ArithmeticStandardProgram.fact W S n u k v))
 (BC:derives G (Le (Add j k) N)) (BV:derives G (Le v N)) :
 derives G (ArithmeticStandardProgram.fact W S n t (Add j k) v):=
 compose G true N T V H W S j n t u k v MH MS CV CW HP HF BC BV.
End ArithmeticHeadPathComposition.
Print Assumptions ArithmeticHeadPathComposition.all_composed.
Print Assumptions ArithmeticHeadPathComposition.append.
Print Assumptions ArithmeticHeadPathComposition.prepend.
