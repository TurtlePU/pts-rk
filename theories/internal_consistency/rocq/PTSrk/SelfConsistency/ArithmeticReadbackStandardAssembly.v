(** Assemble joint count and standard witnesses for literal readback clauses.
    Every existential witness is built; only the original input bounds are used. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticCallBounds ArithmeticPairDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalizedProgram ArithmeticReadbackNodeCases
 ArithmeticHeadPathProgram ArithmeticStandardProgram ArithmeticStandardConstructors ArithmeticStandardBounds ArithmeticStandardPrepend
 ArithmeticReadbackCostProgram ArithmeticReadbackCostOutput ArithmeticReadbackCostConstructors
 ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax.
Module ArithmeticReadbackStandardAssembly.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticReadbackNodeCases.ArithmeticReadbackNodeCases
 ArithmeticReadbackStandardParameters.ArithmeticReadbackStandardParameters ArithmeticReadbackStandardSetup.ArithmeticReadbackStandardSetup
 ArithmeticReadbackStandardOutput.ArithmeticReadbackStandardOutput ArithmeticReadbackStandardSyntax.ArithmeticReadbackStandardSyntax.
Definition leaf G P (variable:bool) n a (HM:derives G (conditions P))
 (HI:derives G (inputs P n (unary (if variable then TVar else TSort) a) (atom (if variable then TVar else TSort)) (unary (if variable then TVar else TSort) a))) :
 derives G (result P false n (unary (if variable then TVar else TSort) a) (atom (if variable then TVar else TSort)) (unary (if variable then TVar else TSort) a)).
Proof.
 eapply introduce with (j:=Zero);[apply zero| |].
 - eapply (ArithmeticReadbackCostConstructors.leaf _ variable);[exact (cost_model G P HM)|].
   eapply ArithmeticReadbackCostOutput.head_bound;[exact (cost_capacity G P HM)|eapply input_certificate;exact HI|apply zero].
 - eapply (ArithmeticStandardConstructors.leaf_intro _ _ _ _ _ variable (if variable then 1 else 0));
   [destruct variable;reflexivity|exact (standard_model G P HM)| |].
   + eapply ArithmeticHeadPathProgram.identity;[exact (path_model G P HM)|].
     eapply ArithmeticStandardBounds.head_bound;[exact (path_capacity G P HM)|eapply input_context;exact HI|
     eapply input_term;exact HI|apply zero|eapply input_term;exact HI].
   + eapply ArithmeticStandardBounds.head_bound;[exact (standard_capacity G P HM)|eapply input_context;exact HI|
     eapply input_term;exact HI|apply zero|eapply input_target;exact HI].
Defined.
Definition atomic_value G P n t d u j (HM:derives G (conditions P))
 (HI:derives G (inputs P n t (unary CVar d) u)) (HJ:derives G (Le j d))
 (HC:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) false d j))
 (HS:derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n t j u)) :
 derives G (result P true n t (unary CVar d) u).
Proof.
 assert (BJ:derives G (Le j (unary CVar d))) by (eapply transitive;[exact HJ|apply forget_successor,right_bound]).
 eapply introduce;[exact BJ| |exact HS].
 eapply ArithmeticReadbackCostConstructors.atomic;[exact (cost_model G P HM)|exact HC|].
 eapply ArithmeticReadbackCostOutput.head_bound;[exact (cost_capacity G P HM)|eapply input_certificate;exact HI|exact BJ].
Defined.
Definition atomic G P n t d u (HM:derives G (conditions P))
 (HI:derives G (inputs P n t (unary CVar d) u)) (HR:derives G (result P false n t d u)) :
 derives G (result P true n t (unary CVar d) u).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HI) as PI;rewrite inputs_rename,ArithmeticArgumentPruning.unary_rename in PI.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename,ArithmeticArgumentPruning.unary_rename.
 eapply atomic_value;[apply under;exact PM|apply under;exact PI|eapply and_left;apply here|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition expansion_value G P n t w s d u j (HM:derives G (conditions P))
 (HI:derives G (inputs P n t (binary CConversion w d) u))
 (HW:derives G (fact (source_table P) (Succ (source_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (HJ:derives G (Le j d))
 (HC:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true d j))
 (HS:derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n s j u)) :
 derives G (result P true n t (binary CConversion w d) u).
Proof.
 assert (BJ:derives G (Le (Succ j) (binary CConversion w d))) by
 (eapply transitive;[apply successor_monotone;exact HJ|apply second_bound]).
 eapply introduce;[exact BJ| |].
 - eapply ArithmeticReadbackCostConstructors.expansion;[exact (cost_model G P HM)|exact HC|].
   eapply ArithmeticReadbackCostOutput.head_bound;[exact (cost_capacity G P HM)|eapply input_certificate;exact HI|exact BJ].
 - eapply ArithmeticStandardPrepend.one_step;
   [exact (path_model G P HM)|exact (standard_model G P HM)|exact (path_capacity G P HM)|exact (standard_capacity G P HM)|exact HW|
   eapply transitive;[exact BJ|eapply input_certificate;exact HI]|eapply input_target;exact HI|exact HS].
Defined.
Definition expansion G P n t w s d u (HM:derives G (conditions P))
 (HI:derives G (inputs P n t (binary CConversion w d) u))
 (HW:derives G (fact (source_table P) (Succ (source_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [n;t;w;s]))
 (HR:derives G (result P true n s d u)) : derives G (result P true n t (binary CConversion w d) u).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HI) as PI;rewrite inputs_rename,binary_rename in PI.
 pose proof (renaming _ _ S HW) as PW;rewrite fact_rename in PW;cbn [map rename_term] in PW.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename,binary_rename.
 eapply expansion_value;[apply under;exact PM|apply under;exact PI|apply under;exact PW|eapply and_left;apply here|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition node_values G q P n a b da db x y i j (HM:derives G (conditions P))
 (HI:derives G (inputs P n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)))
 (BI:derives G (Le i da)) (BJ:derives G (Le j db))
 (CA:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) (first_normal q) da i))
 (CB:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) true db j))
 (SA:derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n a i x))
 (SB:derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) (next q n) b j y)) :
 derives G (result P (normal q) n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)).
Proof.
 assert (BK:derives G (Le (Add i j) (binary (certificate_tag q) da db))).
 { eapply transitive;[apply ArithmeticAdditionOrder.monotone;[exact BI|exact BJ]|].
   eapply transitive;[apply ArithmeticReadbackCostOutput.sum_pair|apply forget_successor,right_bound]. }
 eapply introduce;[exact BK| |].
 - eapply ArithmeticReadbackCostConstructors.node;[exact (cost_model G P HM)|exact CA|exact CB|].
   eapply ArithmeticReadbackCostOutput.head_bound;[exact (cost_capacity G P HM)|eapply input_certificate;exact HI|exact BK].
 - eapply ArithmeticStandardBounds.transport;
   [apply eq_reflexivity|apply eq_reflexivity|apply ArithmeticAdditionOrder.left_zero|apply eq_reflexivity|].
   eapply (ArithmeticStandardConstructors.binary_intro _ _ _ _ _ q (match q with PiNode=>2|LamNode=>3|AppNode=>4 end));
   [destruct q;reflexivity|exact (standard_model G P HM)|exact SA|exact SB| |].
   + eapply ArithmeticHeadPathProgram.identity;[exact (path_model G P HM)|].
     eapply ArithmeticStandardBounds.head_bound;[exact (path_capacity G P HM)|eapply input_context;exact HI|
     eapply input_term;exact HI|apply zero|eapply input_term;exact HI].
   + eapply ArithmeticStandardBounds.head_bound;[exact (standard_capacity G P HM)|eapply input_context;exact HI|
     eapply input_term;exact HI| |eapply input_target;exact HI].
     eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|].
     eapply transitive;[exact BK|eapply input_certificate;exact HI].
Defined.
Definition node_right G q P n a b da db x y i (HM:derives G (conditions P))
 (HI:derives G (inputs P n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)))
 (BI:derives G (Le i da))
 (CA:derives G (ArithmeticReadbackCostProgram.fact (cost_bound P) (cost_table P) (first_normal q) da i))
 (SA:derives G (ArithmeticStandardProgram.fact (standard_bound P) (standard_table P) n a i x))
 (HR:derives G (result P true (next q n) b db y)) :
 derives G (result P (normal q) n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HI) as PI;rewrite inputs_rename,!binary_rename in PI.
 pose proof (renaming _ _ S BI) as PB;cbn [rename_formula] in PB.
 pose proof (renaming _ _ S CA) as PC;rewrite ArithmeticReadbackCostProgram.fact_rename in PC.
 pose proof (renaming _ _ S SA) as PS;rewrite ArithmeticStandardProgram.fact_rename in PS.
 eapply ex_elim;[exact HR|]. unfold shift_formula;rewrite result_rename,!binary_rename.
 eapply (node_values _ q);[apply under;exact PM|apply under;exact PI|apply under;exact PB|eapply and_left;apply here|
 apply under;exact PC|eapply and_left;eapply and_right;apply here|apply under;exact PS|].
 rewrite <-next_rename;eapply and_right;eapply and_right;apply here.
Defined.
Definition node G q P n a b da db x y (HM:derives G (conditions P))
 (HI:derives G (inputs P n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)))
 (HL:derives G (result P (first_normal q) n a da x)) (HR:derives G (result P true (next q n) b db y)) :
 derives G (result P (normal q) n (binary (tag q) a b) (binary (certificate_tag q) da db) (binary (tag q) x y)).
Proof.
 pose proof (renaming _ _ S HM) as PM;rewrite conditions_rename in PM.
 pose proof (renaming _ _ S HI) as PI;rewrite inputs_rename,!binary_rename in PI.
 pose proof (renaming _ _ S HR) as PR;rewrite result_rename,next_rename in PR.
 eapply ex_elim;[exact HL|]. unfold shift_formula;rewrite result_rename,!binary_rename.
 eapply (node_right _ q);[apply under;exact PM|apply under;exact PI|eapply and_left;apply here|
 eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here|apply under;exact PR].
Defined.
End ArithmeticReadbackStandardAssembly.
Print Assumptions ArithmeticReadbackStandardAssembly.leaf.
Print Assumptions ArithmeticReadbackStandardAssembly.expansion.
Print Assumptions ArithmeticReadbackStandardAssembly.node.
