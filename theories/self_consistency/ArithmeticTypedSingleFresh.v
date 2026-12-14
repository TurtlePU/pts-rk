(** The fresh typed entry of single substitution, with its actual rank classifier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticIdentityReplaceSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticTypedLiftSetup ArithmeticTypedLiftOperations ArithmeticTypedClassRecovery
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedSingleOperations
 ArithmeticTypedSingleInput ArithmeticTypedSingleLookups ArithmeticTypedSingleReplacement.
Module ArithmeticTypedSingleFresh.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTypedSingleSetup.ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame.ArithmeticTypedSingleFrame.
Definition construct G H r n D A u a av E B
 (HM:derives G (conditions H)) (HF:derives G (frame H r n D A u a av E))
 (HS:derives G (fact (ArithmeticHereditaryNormalSetup.syntax_table (new_source H)) (Succ (ArithmeticHereditaryNormalSetup.syntax_bound (new_source H))) Shift [Zero;A;B])) :
 derives G (ArithmeticTypedEnvironmentSyntax.witness (new_source H) (target H) r (Succ n) (binary GExtend D A) n D (binary GExtend E u) Zero B).
Proof.
 pose proof (models G H HM) as M.
 pose proof (root G H r n D A u a av E HM HF) as HR.
 pose proof (ArithmeticTypedSingleOperations.normal_identity G H n A HM
  (type_normal G H r n D A u a av E HF)) as NA.
 pose proof (ArithmeticTypedSingleInput.construct G (worker H) (identity H) (new_source H) n A B
  (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M)
  (identity_syntax_cover G H HM) (identity_normal_cover G H HM) (ArithmeticTypedLiftSetup.source_completion_cover G (lift_setup H) M) NA HS) as HB.
 eapply ArithmeticTypedEnvironment.witness_intro.
 - exact (ArithmeticTypedSingleLookups.fresh G (worker H) (target H) n E u
   (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)
   (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M) HR).
 - apply and_intro.
   + exact (ArithmeticTypedSingleReplacement.construct G (worker H) (identity H) (target H) r n D E A u u B
     (ArithmeticTypedLiftSetup.worker_model G (lift_setup H) M) (identity_model G H HM) (ArithmeticTypedLiftSetup.new_target_model G (lift_setup H) M)
     (identity_syntax_cover G H HM) (identity_worker_cover G H HM)
     (ArithmeticTypedLiftOperations.target_completion_cover G (lift_setup H) M) (ArithmeticTypedLiftSetup.target_worker_cover G (lift_setup H) M)
     (worker_rank_bound G H r n D A u a av E HF) NA (identity_value G H r n D A u a av E HF) HR
     (and_right _ _ _ HB) (and_left _ _ _ HB)
     (ArithmeticTypedSingleOperations.target_typing G H n D u A HM (value_typing G H r n D A u a av E HF))).
   + apply imp_intro,under.
     eapply ArithmeticTypedClassRecovery.value;
     [exact (ArithmeticTypedLiftSetup.source_model G (lift_setup H) M)|exact (ArithmeticTypedLiftSetup.source_transport_model G (lift_setup H) M)|
      exact (ArithmeticTypedLiftSetup.source_syntax_cover G (lift_setup H) M)|exact (ArithmeticTypedLiftSetup.source_normal_cover G (lift_setup H) M)|
      exact (ArithmeticTypedLiftSetup.new_source_model G (lift_setup H) M)|exact (ArithmeticTypedLiftSetup.source_output_cover G (lift_setup H) M)|
      exact (ArithmeticTypedLiftSetup.source_output_normal_cover G (lift_setup H) M)|
      eapply and_left;exact (insertion G H r n D A u a av E HM HF)|exact HS|
      exact (rank_numeral G H r n D A u a av E HF)|exact (rank_bound G H r n D A u a av E HF)|
      exact (type_typing G H r n D A u a av E HF)].
Defined.
End ArithmeticTypedSingleFresh.
Print Assumptions ArithmeticTypedSingleFresh.construct.

