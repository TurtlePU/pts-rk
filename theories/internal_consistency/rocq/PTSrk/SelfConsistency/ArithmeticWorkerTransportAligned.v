(** Construct replacement for aligned variables at the index selected by original Shift. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup ArithmeticHereditaryNaturalityOperations ArithmeticEnvironmentMapSetup ArithmeticMappedLookupSyntax ArithmeticMappedLookupConstruction ArithmeticAlignedLookup ArithmeticAlignedLookupAgreement ArithmeticIndexBump ArithmeticShiftIndexView ArithmeticShiftIndexViewSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportVariables.
Module ArithmeticWorkerTransportAligned.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup ArithmeticIndexBump.ArithmeticIndexBump ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticWorkerTransportSyntax.ArithmeticWorkerTransportSyntax ArithmeticWorkerTransportVariables.ArithmeticWorkerTransportVariables.

Definition at_cutoff G P Z V r n k j E F b i q u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z)) (CH:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le (unary TVar b) (worker_bound P)))
 (BK:derives G (Le j (worker_bound P)))
 (HN:derives G (fact (completion_table P) (Succ (completion_bound P)) Natural [b;q]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HE:derives G (aligned P j k E F)) (HQ:derives G (bump j i q)) :
 derives G (certificate P Z V r n k F (unary TVar b) u).
Proof.
 eapply from_lookup;[exact HM|exact HZ|exact CZ|exact CH|exact BR|exact BN|exact BF|exact BT|exact HN|].
 eapply ArithmeticAlignedLookupAgreement.at_index;[|exact HQ].
 exact (ArithmeticAlignedLookup.lookup_transport G (base P) (lookup_bound P) (lookup_table P) k j E F i u
  (alignment_conditions G P HM) (lookup_model G P HM) (lookup_capacity G P HM) BK BF HE HG).
Defined.
Definition variable_at_cutoff G P Z V r n k j E F a i s u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z)) (CH:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le s (worker_bound P)))
 (BK:derives G (Le j (worker_bound P)))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HE:derives G (aligned P j k E F)) (HS:derives G (shifted P j (unary TVar a) s)) :
 derives G (certificate P Z V r n k F s u).
Proof.
 pose proof (push 2 (completion_bound P) G _ HM) as PHM;unfold raise in PHM;rewrite conditions_rename in PHM;cbn [map rename_term] in PHM.
 pose proof (push 2 (completion_bound P) G _ HZ) as PHZ;unfold raise in PHZ;rewrite target_model_rename in PHZ;cbn [map rename_term] in PHZ.
 pose proof (push 2 (completion_bound P) G _ CZ) as PCZ;unfold raise in PCZ;cbn [rename_formula] in PCZ;cbn [map rename_term] in PCZ.
 pose proof (push 2 (completion_bound P) G _ CH) as PCH;unfold raise in PCH;cbn [rename_formula] in PCH;rewrite replacement_limit_rename in PCH;cbn [map rename_term] in PCH.
 pose proof (push 2 (completion_bound P) G _ BR) as PBR;unfold raise in PBR;cbn [rename_formula] in PBR;cbn [map rename_term] in PBR.
 pose proof (push 2 (completion_bound P) G _ BN) as PBN;unfold raise in PBN;cbn [rename_formula] in PBN;cbn [map rename_term] in PBN.
 pose proof (push 2 (completion_bound P) G _ BF) as PBF;unfold raise in PBF;cbn [rename_formula] in PBF;cbn [map rename_term] in PBF.
 pose proof (push 2 (completion_bound P) G _ BT) as PBT;unfold raise in PBT;cbn [rename_formula] in PBT;cbn [map rename_term] in PBT.
 pose proof (push 2 (completion_bound P) G _ BK) as PBK;unfold raise in PBK;cbn [rename_formula] in PBK;cbn [map rename_term] in PBK.
 pose proof (push 2 (completion_bound P) G _ HG) as PHG;unfold raise in PHG;rewrite fact_rename in PHG;cbn [map rename_term] in PHG.
 pose proof (push 2 (completion_bound P) G _ HE) as PHE;unfold raise in PHE;rewrite aligned_rename in PHE;cbn [map rename_term] in PHE.

 pose proof (ArithmeticShiftIndexView.variable_view G (completion_bound P) (completion_table P) j a i s
  (completion_model G P HM) (ArithmeticHereditaryNaturalityOperations.export G P Natural [a;i] HM HN) HS) as HV.
 unfold ArithmeticShiftIndexViewSyntax.result in HV;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite certificate_rename.
 eapply input_equal;[apply symmetry;eapply and_left;apply here|].
 eapply (at_cutoff _ (up_parameters 2 P));[apply under;exact PHM|apply under;exact PHZ|apply under;exact PCZ|apply under;exact PCH|apply under;exact PBR|apply under;exact PBN|apply under;exact PBF| |apply under;exact PBK| |apply under;exact PHG|apply under;exact PHE|].
 - eapply left_equality;[eapply and_left;apply here|apply under;exact PBT].
 - eapply and_left;eapply and_right;apply here.
 - eapply and_right;eapply and_right;apply here.
Defined.
Definition at_index G P Z V r n k E F b i q u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z)) (CH:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le (unary TVar b) (worker_bound P)))
 (BK:derives G (Le (Succ k) (worker_bound P)))
 (HN:derives G (fact (completion_table P) (Succ (completion_bound P)) Natural [b;q]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HE:derives G (aligned P (Succ k) k E F)) (HQ:derives G (bump (Succ k) i q)) :
 derives G (certificate P Z V r n k F (unary TVar b) u).
Proof. exact (at_cutoff G P Z V r n k (Succ k) E F b i q u HM HZ CZ CH BR BN BF BT BK HN HG HE HQ). Defined.
Definition aligned_variable G P Z V r n k E F a i s u (HM:derives G (conditions P)) (HZ:derives G (target_model P Z V))
 (CZ:derives G (Le (lookup_bound P) Z)) (CH:derives G (Le (replacement_limit P) Z))
 (BR:derives G (Le r (worker_bound P))) (BN:derives G (Le n (worker_bound P)))
 (BF:derives G (Le F (worker_bound P))) (BT:derives G (Le s (worker_bound P)))
 (BK:derives G (Le (Succ k) (worker_bound P)))
 (HN:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]))
 (HG:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot EnvGet) [E;i;u]))
 (HE:derives G (aligned P (Succ k) k E F)) (HS:derives G (shifted P (Succ k) (unary TVar a) s)) :
 derives G (certificate P Z V r n k F s u).
Proof. exact (variable_at_cutoff G P Z V r n k (Succ k) E F a i s u HM HZ CZ CH BR BN BF BT BK HN HG HE HS). Defined.
End ArithmeticWorkerTransportAligned.
Print Assumptions ArithmeticWorkerTransportAligned.at_index.
Print Assumptions ArithmeticWorkerTransportAligned.aligned_variable.
