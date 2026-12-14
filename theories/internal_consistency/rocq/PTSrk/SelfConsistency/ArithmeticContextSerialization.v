(** Original Context facts yield original Binary witnesses and Code guards.
    This reuses the shared serialization invariant and Scope serializer. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticGroundHornSyntax
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSerializationAtoms
  ArithmeticSerializationBounds ArithmeticSerializationSyntax ArithmeticSerializationTotalitySyntax ArithmeticSerializationStructural ArithmeticScopeSerialization.
Module ArithmeticContextSerialization.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticHornCases.ArithmeticHornCases
  ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSerializationBounds.ArithmeticSerializationBounds ArithmeticSerializationSyntax.ArithmeticSerializationSyntax
  ArithmeticSerializationTotalitySyntax.ArithmeticSerializationTotalitySyntax.
Import ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Definition empty_step G B R W T n D (MT:derives G (model W T (Succ W))) (HC:derives G (Le (limit B) W))
  (HF:derives G (fact R (Succ B) Context [n;D])) :
  branch context_empty G B R (Succ B) (invoke Context [n;D]) (certificate W T D).
Proof.
  unfold branch;change (derives (matrix context_empty R (Succ B) (invoke Context [n;D])::G)
    (raise 0 (certificate W T D)));rewrite raise_zero.
  match goal with |-derives ?C _=>
    pose proof (argument C context_empty R (Succ B) Context [Zero;atom GEmpty] [n;D] 1 eq_refl (here _ _)) as HD
  end.
  cbn [nth] in HD;unfold up in HD;rewrite term_identity in HD.
  eapply input_equal;[exact HD|].
  apply ArithmeticSerializationAtoms.atom_certificate;[apply under;exact MT|].
  eapply (source_capacity _ Context true);[apply under;exact HC|].
  eapply two_equal;[apply eq_reflexivity|apply symmetry;exact HD|apply under;exact HF].
Defined.
Definition extension_step G B R W T n D (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Context true B R W T) D))
  (HF:derives G (fact R (Succ B) Context [n;D])) :
  branch context_extend G B R (Succ B) (invoke Context [n;D]) (certificate W T D).
Proof.
  pose proof (push 3 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 3 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 3 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 3 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  pose proof (push 3 B G _ HF) as PF;unfold raise in PF;rewrite fact_rename in PF;cbn [map] in PF.
  unfold branch,raise;rewrite certificate_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C context_extend R (Succ B) Context [Succ (Var 0);binary GExtend (Var 1) (Var 2)]
      [n;D] 1 eq_refl (here _ _)) as HI;
    pose proof (premise C context_extend R (Succ B) (invoke Context [n;D]) 0 Context [Var 0;Var 1]
      ltac:(cbn;lia) eq_refl (here _ _)) as HA;
    pose proof (premise C context_extend R (Succ B) (invoke Context [n;D]) 1 Scope [Var 0;Var 2]
      ltac:(cbn;lia) eq_refl (here _ _)) as HB
  end.
  cbn [nth] in HI.
  eapply input_equal;[exact HI|].
  apply ArithmeticSerializationStructural.binary_certificate;[apply under;exact PT| | |].
  - eapply (source_capacity _ Context true);[apply under;exact PC|].
    eapply two_equal;[apply eq_reflexivity|apply symmetry;exact HI|apply under;exact PF].
  - eapply (use_at _ Context true);[eapply prior_value;[apply under;exact PP|eapply right_equality;[exact HI|apply first_bound]]|exact HA].
  - eapply ArithmeticScopeSerialization.serialize;[apply under;exact PS|apply under;exact PT|apply under;exact PC|exact HB].
Defined.
Definition point_step G B R W T n D (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Context true B R W T) D))
  (HF:derives G (fact R (Succ B) Context [n;D])) : derives G (certificate W T D).
Proof.
  eapply checker;[|exact MS|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [context_empty;context_extend] G B R (Succ B) (invoke Context [n;D]) (certificate W T D)).
  split;[exact (empty_step G B R W T n D MT HC HF)|].
  split;[exact (extension_step G B R W T n D MS MT HC HP HF)|exact tt].
Defined.
Definition at_step G B R W T D (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HP:derives G (before (property Context true B R W T) D)) :
  derives G (at_code Context true B R W T D).
Proof.
  pose proof (push 1 B G _ MS) as PS;unfold raise in PS;rewrite model_rename in PS.
  pose proof (push 1 B G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 1 B G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 1 B G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  eapply point_step;[relax PS|relax PT|relax PC|relax PP|apply here].
Defined.
Definition all_total G B R W T (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) : derives G (All (property Context true B R W T)).
Proof.
  apply course_of_values;[apply at_bounded|].
  pose proof (renaming _ _ S MS) as PS;rewrite model_rename in PS.
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;eapply at_step;[apply under;exact PS|apply under;exact PT|apply under;exact PC|].
  match goal with |-derives ?C _=>refine (eq_rect _ (fun A=>derives C A) _ _ (past_property Context true B R W T)) end;apply here.
Defined.
Definition serialize G B R W T n D (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Context [n;D])) : derives G (certificate W T D).
Proof. pose proof (all_elim G _ D (all_total G B R W T MS MT HC)) as H;rewrite property_inst in H;
  exact (use_at G Context true B R W T D n H HF). Defined.
Definition context_code G B R W T n D (MS:derives G (model B R (Succ B))) (MT:derives G (model W T (Succ W)))
  (HC:derives G (Le (limit B) W)) (HF:derives G (fact R (Succ B) Context [n;D])) : derives G (fact T (Succ W) Code [D]).
Proof. apply ArithmeticSerializationStructural.certificate_code;[exact MT|
  exact (source_capacity G Context true B R W D n HC HF)|exact (serialize G B R W T n D MS MT HC HF)]. Defined.
End ArithmeticContextSerialization.
Print Assumptions ArithmeticContextSerialization.all_total.
Print Assumptions ArithmeticContextSerialization.context_code.
