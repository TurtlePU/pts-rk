(** Exhaust every original Lookup in the extended source context. Source
    observations may use a larger fixed model; their exact shifts are
    recovered from bounded original replacement inputs. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticLiftedEnvironmentSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingOffsetParameters ArithmeticBoundedWorkerSetup ArithmeticLookupViews ArithmeticSuccessorDeductions
 ArithmeticSupportedEnvironmentSyntax ArithmeticSupportedLiftFrame ArithmeticSupportedLiftObserved.
Module ArithmeticSupportedLiftAllEntries.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticSupportedLiftFrame.ArithmeticSupportedLiftFrame.
Section Mode.
Variable retained:bool.
Definition index_equal_for G P Q N L r m C n D d l F Z i j A
 (HI:derives G (Eq i j)) (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q N L r m C n D d l F Z i A)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q N L r m C n D d l F Z j A).
Proof.
 pose proof (eq_subst G i j ((ArithmeticSupportedEnvironmentSyntax.witness_for retained)
  (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S P) (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q)
  (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S N) (shift_term L) (shift_term r) (shift_term m)
  (shift_term C) (shift_term n) (shift_term D) (shift_term d) (shift_term l) (shift_term F) (shift_term Z) (Var 0) (shift_term A))) as H.
 unfold inst in H;rewrite !(ArithmeticSupportedEnvironmentSyntax.witness_subst_for retained),
  !ArithmeticTypingOffsetParameters.parameters_inst,!ArithmeticHereditaryNormalSetup.parameters_inst,!instantiate_shift_term in H.
 cbn [subst_term replace_zero] in H;exact (H HI HE).
Defined.
Definition from_lookup_for G S W P Q K Lo L r m C n D d k E l F A T Z Y i B
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (MR:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S)
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.entries_for retained) S P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d k E l F Z))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticBoundedWorkerSetup.source W) r l Z A T))
 (HI:derives G (Le (Succ i) (Succ k)))
 (HL:derives G (ArithmeticTypedEnvironmentSyntax.lookup S (binary GExtend E A) i B)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.witness_for retained) P Q K L r m C n D (Succ d) (Succ l)
  (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y) i B).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ MR) as PMR;unfold raise in PMR;
 rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HE) as PHE;unfold raise in PHE;
 rewrite (ArithmeticSupportedEnvironmentSyntax.entries_rename_for retained) in PHE.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HI) as PHI;unfold raise in PHI;cbn [rename_formula rename_term] in PHI.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G _ _ E A i B MR HL)| |].
 - eapply index_equal_for;[apply symmetry;eapply and_left;apply here|].
   eapply (ArithmeticSupportedLiftObserved.fresh_for retained);[apply under;exact HF|apply under;exact MR|
    apply under;exact HW|eapply and_right;apply here].
 - eapply eliminate;[|apply here].
   unfold raise;rewrite (ArithmeticSupportedEnvironmentSyntax.witness_rename_for retained),binary_rename,
    ArithmeticLiftedEnvironmentSyntax.lifted_rename;cbn [rename_term].
   eapply index_equal_for;[apply symmetry;eapply and_left;apply here|].
   eapply ((ArithmeticSupportedLiftObserved.successor_for retained) _ (ArithmeticBoundedWorkerSetup.up_parameters 2 W)
    (ArithmeticTypingOffsetParameters.up_parameters 2 P) (ArithmeticTypingOffsetParameters.up_parameters 2 Q)
    (ArithmeticHereditaryNormalSetup.up_parameters 2 K));
   [apply under;refine (weaken _ _ _ _ PHF);apply context_inclusion;intros Z0 HZ;right;exact HZ|
    apply under;refine (weaken _ _ _ _ PMR);apply context_inclusion;intros Z0 HZ;right;exact HZ|
    |eapply and_right;eapply and_right;apply here].
   eapply (ArithmeticSupportedEnvironmentSyntax.use_entries_for retained);
   [apply under;refine (weaken _ _ _ _ PHE);apply context_inclusion;intros Z0 HZ;right;exact HZ|
    |eapply and_left;eapply and_right;apply here].
   apply reflects;eapply left_equality;
   [apply ArithmeticEquality.successor;eapply and_left;apply here|
    apply under;refine (weaken _ _ _ _ PHI);apply context_inclusion;intros Z0 HZ;right;exact HZ].
Defined.
Definition construct_for G S W P Q K Lo L r m C n D d k E l F A T Z Y
 (HF:derives G (frame W P Q K L d l F T Z Y))
 (MR:derives G (model (ArithmeticHereditaryNormalSetup.syntax_bound S) (ArithmeticHereditaryNormalSetup.syntax_table S)
  (Succ (ArithmeticHereditaryNormalSetup.syntax_bound S))))
 (HE:derives G ((ArithmeticSupportedEnvironmentSyntax.entries_for retained) S P Q (ArithmeticBoundedWorkerSetup.source W)
  Lo r m C n D d k E l F Z))
 (HW:derives G (ArithmeticTypedEnvironmentSyntax.replaced (ArithmeticBoundedWorkerSetup.source W) r l Z A T)) :
 derives G ((ArithmeticSupportedEnvironmentSyntax.entries_for retained) S P Q K L r m C n D (Succ d)
  (Succ k) (binary GExtend E A) (Succ l) (binary GExtend F T) (ArithmeticLiftedEnvironmentSyntax.lifted Y)).
Proof.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HF) as PHF;unfold raise in PHF;rewrite frame_rename in PHF.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ MR) as PMR;unfold raise in PMR;
 rewrite model_rename in PMR;cbn [rename_term] in PMR.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HE) as PHE;unfold raise in PHE;
 rewrite (ArithmeticSupportedEnvironmentSyntax.entries_rename_for retained) in PHE.
 pose proof (push 2 (ArithmeticHereditaryNormalSetup.syntax_bound S) G _ HW) as PHW;unfold raise in PHW;
 rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in PHW.
 unfold ArithmeticSupportedEnvironmentSyntax.entries_for;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply (from_lookup_for _ (ArithmeticHereditaryNormalSetup.up_parameters 2 S)
  (ArithmeticBoundedWorkerSetup.up_parameters 2 W) (ArithmeticTypingOffsetParameters.up_parameters 2 P)
  (ArithmeticTypingOffsetParameters.up_parameters 2 Q) (ArithmeticHereditaryNormalSetup.up_parameters 2 K));
 [relax PHF|relax PMR|relax PHE|relax PHW|apply under,here|apply here].
Defined.
End Mode.
Definition index_equal := index_equal_for false.
Definition from_lookup := from_lookup_for false.
Definition construct := construct_for false.
End ArithmeticSupportedLiftAllEntries.
Print Assumptions ArithmeticSupportedLiftAllEntries.construct.
