(** Actual bounded readback construction along every accepted head path. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHeadPathProgram ArithmeticHeadReadbackEnvelope ArithmeticHeadReadbackOutput ArithmeticHeadReadbackConstruction ArithmeticHeadReadbackSyntax.
Module ArithmeticHeadReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHeadReadbackSyntax.ArithmeticHeadReadbackSyntax.
Import ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticHeadReadbackOutput.ArithmeticHeadReadbackOutput
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds.
Import ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticAdditionOrder.ArithmeticAdditionOrder.
Definition successor_index G i j k (HE:derives G (Eq (Succ i) j)) : derives G (Eq (Succ (Add i k)) (Add j k)).
Proof. eapply transitivity;[apply symmetry,left_successor|apply addition_left;exact HE]. Defined.
Definition zero_index G j k (HE:derives G (Eq Zero j)) : derives G (Eq k (Add j k)).
Proof. eapply transitivity;[apply symmetry,left_zero|apply addition_left;exact HE]. Defined.
Definition identity_branch G V H N T M U B n t j u k v
 (HR:derives G (certificate B M U n u k v)) :
 branch ArithmeticHeadPathProgram.identity_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (certificate B M U n t (Add j k) v).
Proof.
 pose proof (push 2 V G _ HR) as PR;unfold raise in PR;rewrite certificate_rename in PR.
 unfold branch,raise;rewrite certificate_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C ArithmeticHeadPathProgram.identity_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 3 eq_refl (here _ _)) as HU
 end.
 eapply count_equal;[apply zero_index;exact HJ|].
 eapply source_equal;[eapply transitivity;[apply symmetry;exact HU|exact HT]|apply under;exact PR].
Defined.
Definition step_branch G V H N T M U R m B n t j u k v
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MU:derives G (ArithmeticNormalizedFacts.model M R m U (Succ M)))
 (HC:derives G (Le (limit B) M))
 (BN:derives G (Le N B)) (BV:derives G (Le V B))
 (HP:derives G (before (property V H M U B) j))
 (HK:derives G (Le (Add j k) B)) (HV:derives G (Le v B))
 (HR:derives G (certificate B M U n u k v)) :
 branch ArithmeticHeadPathProgram.step_rule G V T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) (certificate B M U n t (Add j k) v).
Proof.
 pose proof (push 6 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 6 V G _ MU) as PU;unfold raise in PU;rewrite ArithmeticNormalizedFacts.model_rename in PU.
 pose proof (push 6 V G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 6 V G _ BN) as PN;unfold raise in PN;cbn [rename_formula rename_term] in PN.
 pose proof (push 6 V G _ BV) as PV;unfold raise in PV;cbn [rename_formula rename_term] in PV.
 pose proof (push 6 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 pose proof (push 6 V G _ HK) as PK;unfold raise in PK;cbn [rename_formula rename_term] in PK.
 pose proof (push 6 V G _ HV) as PO;unfold raise in PO;cbn [rename_formula rename_term] in PO.
 pose proof (push 6 V G _ HR) as PR;unfold raise in PR;rewrite certificate_rename in PR.
 unfold branch,raise;rewrite certificate_rename;cbn [rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as Hscope;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as Hsource;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 2 eq_refl (here _ _)) as Hcount;
 pose proof (argument C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V) Context
 [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 3 eq_refl (here _ _)) as Htarget;
 pose proof (recursive_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 Context [Var 0;Var 5;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as PATH;
 pose proof (external_premise C ArithmeticHeadPathProgram.step_rule T (Succ N) H (Succ V)
 (ArithmeticHeadPathProgram.query n t j u) 0 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)
 [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as WEAK;
 assert (Bnext:derives C (Le (Succ (Add (Var 2) (up 6 k))) (up 6 B)))
 end.
 { eapply left_equality;[apply symmetry,successor_index;exact Hcount|apply under;exact PK]. }
 eapply count_equal;[apply successor_index;exact Hcount|].
 eapply ArithmeticHeadReadbackConstruction.step;
 [apply under;exact PN|apply under;exact PC|apply under;exact PT|apply under;exact PU| |exact Bnext|apply under;exact PO|].
 - eapply transport;[|exact WEAK].
   split;[exact Hscope|split;[exact Hsource|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply use_at;
   [eapply prior_value;[apply under;exact PP|eapply right_equality;[exact Hcount|apply reflexive]]|
    apply under;exact PV|apply under;exact PO| |apply forget_successor;exact Bnext|apply under;exact PR].
   eapply transport;[|exact PATH].
   split;[exact Hscope|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact Htarget|exact tt]]]].
Defined.
Definition point_step G V H N T M U R m B j n t u k v
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MU:derives G (ArithmeticNormalizedFacts.model M R m U (Succ M)))
 (HC:derives G (Le (limit B) M))
 (BN:derives G (Le N B)) (BV:derives G (Le V B))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HP:derives G (before (property V H M U B) j))
 (HV:derives G (Le v B))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HK:derives G (Le (Add j k) B)) (HR:derives G (certificate B M U n u k v)) :
 derives G (certificate B M U n t (Add j k) v).
Proof.
 eapply ArithmeticHeadPathProgram.cases;[|exact MH|exact HF].
 split;[exact (identity_branch G V H N T M U B n t j u k v HR)|].
 split;[exact (step_branch G V H N T M U R m B n t j u k v MT MU HC BN BV HP HK HV HR)|exact tt].
Defined.
Definition at_step G V H N T M U R m B j
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MU:derives G (ArithmeticNormalizedFacts.model M R m U (Succ M)))
 (HC:derives G (Le (limit B) M))
 (BN:derives G (Le N B)) (BV:derives G (Le V B))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HP:derives G (before (property V H M U B) j)) : derives G (at_code V H M U B j).
Proof.
 pose proof (push 5 B G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (push 5 B G _ MU) as PU;unfold raise in PU;rewrite ArithmeticNormalizedFacts.model_rename in PU.
 pose proof (push 5 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 5 B G _ BN) as PN;unfold raise in PN;cbn [rename_formula rename_term] in PN.
 pose proof (push 5 B G _ BV) as PV;unfold raise in PV;cbn [rename_formula rename_term] in PV.
 pose proof (push 5 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.

 pose proof (push 5 B G _ MH) as PH;unfold raise in PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro,imp_intro.
 eapply point_step;
 [relax PT|relax PU|relax PC|relax PN|relax PV|relax PH|relax PP| |
  apply under,under,here|apply under,here|apply here].
 apply under,under,under;exact (ArithmeticClauseAssignments.variable_bound 5 B G 0 ltac:(lia)).
Defined.
Definition all_backward G V H N T M U R m B
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MU:derives G (ArithmeticNormalizedFacts.model M R m U (Succ M)))
 (HC:derives G (Le (limit B) M))
 (BN:derives G (Le N B)) (BV:derives G (Le V B))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H)) : derives G (All (property V H M U B)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
 pose proof (renaming _ _ S MU) as PU;rewrite ArithmeticNormalizedFacts.model_rename in PU.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S BN) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ S BV) as PV;cbn [rename_formula] in PV.
 pose proof (renaming _ _ S MH) as PH;rewrite ArithmeticHeadPathProgram.model_rename in PH.
 apply all_intro,imp_intro.
 eapply at_step;
 [apply under;exact PT|apply under;exact PU|apply under;exact PC|apply under;exact PN|apply under;exact PV|apply under;exact PH|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V H M U B)) end;apply here.
Defined.
Definition prepend G V H N T M U R m B j n t u k v
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MU:derives G (ArithmeticNormalizedFacts.model M R m U (Succ M)))
 (HC:derives G (Le (limit B) M))
 (BN:derives G (Le N B)) (BV:derives G (Le V B))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HV:derives G (Le v B))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HK:derives G (Le (Add j k) B)) (HR:derives G (certificate B M U n u k v)) :
 derives G (certificate B M U n t (Add j k) v).
Proof.
 pose proof (all_elim G _ j (all_backward G V H N T M U R m B MT MU HC BN BV MH)) as K;rewrite property_inst in K.
 exact (use_at G V H M U B j n t u k v K BV HV HF HK HR).
Defined.
Definition backward G V H N T M U R m j n t u d v
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MU:derives G (ArithmeticNormalizedFacts.model M R m U (Succ M)))
 (HC:derives G (Le (limit (Add V N)) M))
 (MH:derives G (ArithmeticHeadPathProgram.model V T (Succ N) H))
 (HF:derives G (ArithmeticHeadPathProgram.fact V H n t j u))
 (HR:derives G (fact T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;d;v])) :
 derives G (certificate (Add V N) M U n t j v).
Proof.
 eapply count_equal;[apply arithmetic,addition_zero|].
 eapply prepend;
 [exact MT|exact MU|exact HC|apply ArithmeticDigitBounds.extend_left|apply extend_right|exact MH| |exact HF| |].
 - eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;u;d;v] 3 HR)|apply ArithmeticDigitBounds.extend_left].
 - eapply left_equality;[apply symmetry;apply arithmetic,addition_zero|].
   eapply transitive;[apply reflects;exact (field_bound G H (Succ V) Context [n;t;j;u] 2 HF)|apply extend_right].
 - eapply ArithmeticHeadReadbackConstruction.identity;
   [apply ArithmeticDigitBounds.extend_left|exact HC|exact MT|exact MU|exact HR].
Defined.
End ArithmeticHeadReadback.
Print Assumptions ArithmeticHeadReadback.all_backward.
Print Assumptions ArithmeticHeadReadback.prepend.
Print Assumptions ArithmeticHeadReadback.backward.
