(** Complete bounded path-length induction inside EA. Every accepted counted
    head path preserves readback and spends at least one certificate-code unit
    per step. All readbacks remain in the original supplied normal model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHeadPathProgram ArithmeticReadbackHeadForward ArithmeticHeadPathReadbackSyntax.
Module ArithmeticHeadPathReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHeadPathReadbackSyntax.ArithmeticHeadPathReadbackSyntax.
Definition advance G V H N T W R n t w s j u d v
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (HW:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v]))
 (HP:derives G (at_code V H N T j))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n s j u)) : derives G (result N T n u (Succ j) d v).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as PP;rewrite at_rename in PP.
 pose proof (renaming _ _ Datatypes.S HF) as PF;rewrite ArithmeticHeadPathProgram.fact_rename in PF.
 eapply ex_elim;[exact (ArithmeticReadbackHeadForward.forward G N W R T n t w s d v MR MT HW HR)|].
 unfold shift_formula;rewrite result_rename;cbn [rename_term].
 eapply ArithmeticHeadPathReadbackSyntax.successor;[eapply and_left;eapply and_right;apply here|].
 eapply use_at;[apply under;exact PP|apply under;exact PF|eapply and_right;eapply and_right;apply here].
Defined.
Definition identity_branch G V H N T n t j u d v
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])) :
 branch ArithmeticHeadPathProgram.identity_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (result N T n u j d v).
Proof.
 pose proof (push 2 V G _ HR) as PR;unfold raise in PR;rewrite fact_rename in PR;cbn [map rename_term] in PR.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 3 eq_refl (here _ _)) as HU
 end.
 eapply count_equal;[exact HJ|apply ArithmeticHeadPathReadbackSyntax.identity].
 eapply transport;[|apply under;exact PR].
 split;[apply eq_reflexivity|split;[eapply transitivity;[apply symmetry;exact HT|exact HU]|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition step_branch G V H N T W R n t j u d v
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (HP:derives G (before (property V H N T) j))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (result N T n u j d v).
Proof.
 pose proof (push 6 V G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 6 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 V G _ HR) as PR;unfold raise in PR;rewrite fact_rename in PR;cbn [map rename_term] in PR.
 unfold branch,raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as HN;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as HU;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK
 end.
 eapply count_equal;[exact HJ|].
 eapply advance;[apply under;exact PM|apply under;exact PT| |apply under;exact PR| |].
 - eapply transport;[|exact WEAK].
   split;[exact HN|split;[exact HT|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HJ|apply reflexive]].
 - eapply transport;[|exact PATH].
   split;[exact HN|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact HU|exact tt]]]].
Defined.
Definition point_step G V H N T W R j n t u d v
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HP:derives G (before (property V H N T) j))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])) :
 derives G (result N T n u j d v).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[exact (identity_branch G V H N T n t j u d v HR)|].
 split;[exact (step_branch G V H N T W R n t j u d v MR MT HP HR)|exact tt].
Defined.
Definition at_step G V H N T W R j
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HP:derives G (before (property V H N T) j)) : derives G (at_code V H N T j).
Proof.
 pose proof (push 5 (Add V N) G _ MR) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 5 (Add V N) G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 5 (Add V N) G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 pose proof (push 5 (Add V N) G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[relax PM|relax PT|relax PH|relax PP|apply under,here|apply here].
Defined.
Definition all_forward G V H N T W R
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H)) : derives G (All (property V H N T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ Datatypes.S MR) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ Datatypes.S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 apply all_intro,imp_intro.
 eapply at_step;[apply under;exact PM|apply under;exact PT|apply under;exact PH|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V H N T)) end;apply here.
Defined.
Definition forward G V H N T W R j n t u d v
 (MR:derives G (ArithmeticCheckerFacts.model W R (Succ W)))
 (MT:derives G (ArithmeticNormalizedFacts.model N R (Succ W) T (Succ N)))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;t;d;v])) :
 derives G (result N T n u j d v).
Proof.
 pose proof (all_elim G _ j (all_forward G V H N T W R MR MT MH)) as K;rewrite property_inst in K.
 exact (use_at G V H N T j n t u d v K HF HR).
Defined.
Definition length_bound G N T n u j d v (HR:derives G (result N T n u j d v)) : derives G (Le j d).
Proof.
 eapply ex_elim;[exact HR|].
 eapply transitive;[apply extend_right|eapply and_left;eapply and_right;apply here].
Defined.
End ArithmeticHeadPathReadback.
Print Assumptions ArithmeticHeadPathReadback.all_forward.
Print Assumptions ArithmeticHeadPathReadback.forward.
Print Assumptions ArithmeticHeadPathReadback.length_bound.
