(** Bounded course-of-values recovery of original Binary certificates.
    Destination capacity depends only on the actual tree code, never the
    source model carrier or its hidden serialization witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticPairDeductions ArithmeticTreeCodes ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerRules ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationAtoms ArithmeticSerializationPairs ArithmeticBinarySerializationRecoverySyntax.
Module ArithmeticBinarySerializationRecovery.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax ArithmeticSerializationAtoms.ArithmeticSerializationAtoms ArithmeticSerializationPairs.ArithmeticSerializationPairs ArithmeticBinarySerializationRecoverySyntax.ArithmeticBinarySerializationRecoverySyntax.
Lemma atom_size tag : local_count (binary_atom tag)=0.
Proof. destruct tag;reflexivity. Qed.
Definition atom_step G tag B R W T t b d (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (limit t) W)) :
 branch (binary_atom tag) G B R (Succ B) (invoke Binary [t;b;d]) (certificate W T t).
Proof.
 unfold branch;rewrite atom_size,raise_zero;cbn [context].
 match goal with |-derives ?C _=>
 pose proof (argument C (binary_atom tag) R (Succ B) Binary
 [atom tag;Add (numeral 64) (Mul (numeral 2) (atom tag));numeral 6] [t;b;d] 0 eq_refl (here _ _)) as HE end.
 rewrite atom_size in HE;cbn [nth] in HE;unfold up in HE;rewrite term_identity in HE.
 eapply input_equal;[exact HE|].
 apply atom_certificate;[apply under;exact MT|].
 eapply capacity_equal;[apply symmetry;exact HE|apply under;exact HC].
Defined.
Definition atom_branches G tags B R W T t b d (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (limit t) W)) :
 branches (map binary_atom tags) G B R (Succ B) (invoke Binary [t;b;d]) (certificate W T t).
Proof. induction tags;[exact tt|split;[apply atom_step;assumption|exact IHtags]]. Defined.
Definition pair_step G B R W T t b d (MT:derives G (model W T (Succ W)))
 (HC:derives G (Le (limit t) W)) (HP:derives G (before (property B R W T) t)) :
 branch binary_pair G B R (Succ B) (invoke Binary [t;b;d]) (certificate W T t).
Proof.
 pose proof (push 7 B G _ MT) as PM;unfold raise in PM;rewrite model_rename in PM.
 pose proof (push 7 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (push 7 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 unfold branch;change (derives (matrix binary_pair R (Succ B) (invoke Binary [t;b;d])::context 7 B G)
 (raise 7 (certificate W T t))).
 unfold raise;rewrite certificate_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C binary_pair R (Succ B) Binary
 [pair_term (Var 0) (Var 1);Var 2;Succ (Add (Var 4) (Var 6))] [t;b;d] 0 eq_refl (here _ _)) as HE;
 pose proof (premise C binary_pair R (Succ B) (invoke Binary [t;b;d]) 0 Binary [Var 0;Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (premise C binary_pair R (Succ B) (invoke Binary [t;b;d]) 1 Binary [Var 1;Var 5;Var 6] ltac:(cbn;lia) eq_refl (here _ _)) as HB;
 assert (HC1:derives C (Le (limit (pair_term (Var 0) (Var 1))) (up 7 W))) by
 (eapply capacity_equal;[apply symmetry;exact HE|relax PC]) end.
 cbn [nth] in HE.
 eapply input_equal;[exact HE|].
 apply pair_certificate;[relax PM|exact HC1| |].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply left_bound]]|exact HA|].
   eapply transitive;[apply limit_monotone,forget_successor,left_bound|exact HC1].
 - eapply use_at;[eapply prior_value;[relax PP|eapply right_equality;[exact HE|apply right_bound]]|exact HB|].
   eapply transitive;[apply limit_monotone,forget_successor,right_bound|exact HC1].
Defined.
Definition point_step G B R W T t b d (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HP:derives G (before (property B R W T) t))
 (HF:derives G (fact R (Succ B) Binary [t;b;d])) (HC:derives G (Le (limit t) W)) :
 derives G (certificate W T t).
Proof.
 eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
 change (branches (binary_pair::map binary_atom all_tags) G B R (Succ B) (invoke Binary [t;b;d]) (certificate W T t)).
 split;[exact (pair_step G B R W T t b d MT HC HP)|apply atom_branches;assumption].
Defined.
Definition at_step G B R W T t (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HP:derives G (before (property B R W T) t)) :
 derives G (at_code B R W T t).
Proof.
 pose proof (push 2 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
 pose proof (push 2 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
 pose proof (push 2 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply point_step;[relax PS|relax PT|relax PP|apply under,here|apply here].
Defined.
Definition all_recover G B R W T (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) : derives G (All (property B R W T)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S MS) as PS;rewrite model_rename in PS.
 pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
 apply all_intro,imp_intro;eapply at_step;[relax PS|relax PT|].
 match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property B R W T)) end.
 apply here.
Defined.
Definition recover G B R W T t b d (MS:derives G (model B R (Succ B)))
 (MT:derives G (model W T (Succ W))) (HF:derives G (fact R (Succ B) Binary [t;b;d]))
 (HC:derives G (Le (limit t) W)) : derives G (certificate W T t).
Proof.
 pose proof (all_elim G _ t (all_recover G B R W T MS MT)) as H;rewrite property_inst in H.
 exact (use_at G B R W T t b d H HF HC).
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (Imp (model (Var 6) (Var 5) (Succ (Var 6))) (Imp (model (Var 4) (Var 3) (Succ (Var 4))) (Imp (fact (Var 5) (Succ (Var 6)) Binary [(Var 2);(Var 1);(Var 0)]) (Imp (Le (limit (Var 2)) (Var 4)) (certificate (Var 4) (Var 3) (Var 2))))))))))))).
Proof. do 7 apply all_intro;do 4 apply imp_intro;eapply (recover _ (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticBinarySerializationRecovery.
Print Assumptions ArithmeticBinarySerializationRecovery.all_recover.
Print Assumptions ArithmeticBinarySerializationRecovery.recover.
Print Assumptions ArithmeticBinarySerializationRecovery.universal.
