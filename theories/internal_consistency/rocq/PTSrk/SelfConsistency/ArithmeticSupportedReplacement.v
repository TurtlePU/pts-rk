(** Actual bounded-worker witnesses preserve both kinds of typing support.
    The new replacement and its type Shift are constructed, not assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticArgumentPruning
 ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticBoundedWorkerSetup ArithmeticBoundedWorkerSyntax
 ArithmeticBoundedWorkerLift ArithmeticBoundedTypedReplacement ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup
 ArithmeticOffsetSubstitutionSetup ArithmeticLiftedEnvironmentSyntax ArithmeticPrefixTypingSupport ArithmeticSupportedReplacementSyntax ArithmeticTypingSupportSelection.
Module ArithmeticSupportedReplacement.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBoundedWorkerSetup.ArithmeticBoundedWorkerSetup
 ArithmeticBoundedWorkerSyntax.ArithmeticBoundedWorkerSyntax ArithmeticSupportedReplacementSyntax.ArithmeticSupportedReplacementSyntax.
Lemma order_rename f a b : rename_formula f (Le a b)=Le (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Section Mode.
Variable retained:bool.
Definition from_witness_for G P Q L Lnew m D d r n E t F A u v z
 (HP:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (ArithmeticBoundedTypedReplacement.cover P Q))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions Q))))
 (HE:derives G ((ArithmeticTypingSupportSelection.support retained) Q L m D d n F u v))
 (HA:derives G (fact (ArithmeticTypingOffsetParameters.out_original Q) (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) Code [A]))
 (HU:derives G (shifted P Zero u z))
 (HL:derives G (Le (invoke Lookup [binary GExtend F A;n;range_bound P]) (ArithmeticTypingOffsetParameters.out_bound Q)))
 (BZ:derives G (Le z Lnew)) (BN:derives G (Le (Succ n) Lnew))
 (HW:derives G (replace_witness P r (Succ n) Zero E t v)) :
 derives G ((ArithmeticSupportedReplacementSyntax.result_for retained) P Q Lnew m D (Succ d) r (Succ n) E t (binary GExtend F A) z v).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite conditions_rename in PHP;cbn [map] in PHP;rewrite ?binary_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PHQ;cbn [map] in PHQ;rewrite ?binary_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite ArithmeticBoundedTypedReplacement.cover_rename in PHC;cbn [map] in PHC;rewrite ?binary_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HD) as PHD;rewrite order_rename in PHD;cbn [map] in PHD;rewrite ?binary_rename in PHD.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite (ArithmeticTypingSupportSelection.support_rename retained) in PHE;cbn [map] in PHE;rewrite ?binary_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HA) as PHA;rewrite fact_rename in PHA;cbn [map] in PHA;rewrite ?binary_rename in PHA.
 pose proof (renaming _ _ Datatypes.S HU) as PHU;rewrite shifted_rename in PHU;cbn [map] in PHU;rewrite ?binary_rename in PHU.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;rewrite order_rename,invoke_rename in PHL;cbn [map] in PHL;rewrite ?binary_rename in PHL.
 pose proof (renaming _ _ Datatypes.S BZ) as PBZ;rewrite order_rename in PBZ;cbn [map] in PBZ;rewrite ?binary_rename in PBZ.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;rewrite order_rename in PBN;cbn [map] in PBN;rewrite ?binary_rename in PBN.
 eapply ex_elim;[exact HW|].
 unfold shift_formula;rewrite (ArithmeticSupportedReplacementSyntax.result_rename_for retained),binary_rename;cbn [rename_term].
 eapply (ArithmeticSupportedReplacementSyntax.introduce_for retained);[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|].
 eapply ((ArithmeticTypingSupportSelection.advance retained) _ (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q));
 [relax PHQ|relax PHD|relax PHE|relax PHA| | | |relax PBZ|relax PBN].
 - eapply (ArithmeticBoundedTypedReplacement.export_shift _ (rename_parameters Datatypes.S P));[relax PHP|relax PHQ|relax PHC|relax PHU].
 - eapply (ArithmeticBoundedTypedReplacement.export_shift _ (rename_parameters Datatypes.S P));[relax PHP|relax PHQ|relax PHC|do 2 eapply and_right;apply here].
 - eapply transitive;[|relax PHL].
   apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply reflexive]]]].
   eapply and_left;apply here.
Defined.
Definition fresh_from_witness_for G P Q L m D d r n E t F A
 (HP:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (ArithmeticBoundedTypedReplacement.cover P Q))
 (HE:derives G (fact (ArithmeticTypingOffsetParameters.out_original Q) (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) Code [F]))
 (HN:derives G (Le (invoke Natural [Zero;Zero]) (ArithmeticTypingOffsetParameters.out_bound Q)))
 (HL:derives G (Le (invoke Lookup [binary GExtend F A;Zero;range_bound P]) (ArithmeticTypingOffsetParameters.out_bound Q)))
 (BU:derives G (Le (unary TVar Zero) L)) (BN:derives G (Le (Succ n) L))
 (HW:derives G (replace_witness P r (Succ n) Zero E t A)) :
 derives G ((ArithmeticSupportedReplacementSyntax.result_for retained) P Q L m D (Succ d) r (Succ n) E t (binary GExtend F A) (unary TVar Zero) A).
Proof.
 pose proof (renaming _ _ Datatypes.S HP) as PHP;rewrite conditions_rename in PHP;cbn [map] in PHP;rewrite ?binary_rename in PHP.
 pose proof (renaming _ _ Datatypes.S HQ) as PHQ;rewrite ArithmeticTypingOffsetSetup.conditions_rename in PHQ;cbn [map] in PHQ;rewrite ?binary_rename in PHQ.
 pose proof (renaming _ _ Datatypes.S HC) as PHC;rewrite ArithmeticBoundedTypedReplacement.cover_rename in PHC;cbn [map] in PHC;rewrite ?binary_rename in PHC.
 pose proof (renaming _ _ Datatypes.S HE) as PHE;rewrite fact_rename in PHE;cbn [map] in PHE;rewrite ?binary_rename in PHE.
 pose proof (renaming _ _ Datatypes.S HN) as PHN;rewrite order_rename,invoke_rename in PHN;cbn [map] in PHN;rewrite ?binary_rename in PHN.
 pose proof (renaming _ _ Datatypes.S HL) as PHL;rewrite order_rename,invoke_rename in PHL;cbn [map] in PHL;rewrite ?binary_rename in PHL.
 pose proof (renaming _ _ Datatypes.S BU) as PBU;rewrite order_rename,unary_rename in PBU;cbn [map] in PBU;rewrite ?binary_rename in PBU.
 pose proof (renaming _ _ Datatypes.S BN) as PBN;rewrite order_rename in PBN;cbn [map] in PBN;rewrite ?binary_rename in PBN.
 eapply ex_elim;[exact HW|].
 unfold shift_formula;rewrite (ArithmeticSupportedReplacementSyntax.result_rename_for retained),binary_rename,unary_rename;cbn [rename_term].
 eapply (ArithmeticSupportedReplacementSyntax.introduce_for retained);[eapply and_left;apply here|eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here|].
 eapply ((ArithmeticTypingSupportSelection.fresh retained) _ (ArithmeticTypingOffsetParameters.rename_parameters Datatypes.S Q));
 [relax PHQ|relax PHE| |relax PHN| |relax PBU|relax PBN].
 - eapply (ArithmeticBoundedTypedReplacement.export_shift _ (rename_parameters Datatypes.S P));[relax PHP|relax PHQ|relax PHC|do 2 eapply and_right;apply here].
 - eapply transitive;[|relax PHL].
   apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply reflexive]]]].
   eapply and_left;apply here.
Defined.
Definition lift_entry_for G P Q L Lnew m D d r n E a v X s F A u z
 (HP:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (ArithmeticBoundedTypedReplacement.cover P Q))
 (HD:derives G (Le (Succ d) (ArithmeticOffsetSubstitutionSetup.source_bound (ArithmeticTypingOffsetParameters.substitutions Q))))
 (HE:derives G ((ArithmeticTypingSupportSelection.support retained) Q L m D d n F u v))
 (HA:derives G (fact (ArithmeticTypingOffsetParameters.out_original Q) (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) Code [A]))
 (HU:derives G (shifted P Zero u z))
 (HL:derives G (Le (invoke Lookup [binary GExtend F A;n;range_bound P]) (ArithmeticTypingOffsetParameters.out_bound Q)))
 (BZ:derives G (Le z Lnew)) (BN:derives G (Le (Succ n) Lnew))
 (HW:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;a;v]))
 (NE:derives G (source_environment P n E)) (HX:derives G (ArithmeticBoundedWorkerLift.envshift P E X))
 (HR:derives G (rooted P n E (ArithmeticLiftedEnvironmentSyntax.lifted X)))
 (BS:derives G (Le s (range_bound P))) (HS:derives G (shifted P Zero a s)) :
 derives G ((ArithmeticSupportedReplacementSyntax.result_for retained) P Q Lnew m D (Succ d) r (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted X) s (binary GExtend F A) z v).
Proof.
 exact (from_witness_for G P Q L Lnew m D d r n (ArithmeticLiftedEnvironmentSyntax.lifted X) s F A u v z
 HP HQ HC HD HE HA HU HL BZ BN (ArithmeticBoundedWorkerLift.with_shift G P r n E a v X s HP HW NE HX HR BS HS)).
Defined.
Definition fresh_lift_for G P Q L m D d r n E a A X s F
 (HP:derives G (conditions P)) (HQ:derives G (ArithmeticTypingOffsetSetup.conditions Q))
 (HC:derives G (ArithmeticBoundedTypedReplacement.cover P Q))
 (HE:derives G (fact (ArithmeticTypingOffsetParameters.out_original Q) (Succ (ArithmeticTypingOffsetParameters.out_bound Q)) Code [F]))
 (HN:derives G (Le (invoke Natural [Zero;Zero]) (ArithmeticTypingOffsetParameters.out_bound Q)))
 (HL:derives G (Le (invoke Lookup [binary GExtend F A;Zero;range_bound P]) (ArithmeticTypingOffsetParameters.out_bound Q)))
 (BU:derives G (Le (unary TVar Zero) L)) (BN:derives G (Le (Succ n) L))
 (HW:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot Replace) [r;n;E;a;A]))
 (NE:derives G (source_environment P n E)) (HX:derives G (ArithmeticBoundedWorkerLift.envshift P E X))
 (HR:derives G (rooted P n E (ArithmeticLiftedEnvironmentSyntax.lifted X)))
 (BS:derives G (Le s (range_bound P))) (HS:derives G (shifted P Zero a s)) :
 derives G ((ArithmeticSupportedReplacementSyntax.result_for retained) P Q L m D (Succ d) r (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted X) s (binary GExtend F A) (unary TVar Zero) A).
Proof.
 exact (fresh_from_witness_for G P Q L m D d r n (ArithmeticLiftedEnvironmentSyntax.lifted X) s F A HP HQ HC HE HN HL BU BN
 (ArithmeticBoundedWorkerLift.with_shift G P r n E a A X s HP HW NE HX HR BS HS)).
Defined.
End Mode.
Definition from_witness := from_witness_for false.
Definition fresh_from_witness := fresh_from_witness_for false.
Definition lift_entry := lift_entry_for false.
Definition fresh_lift := fresh_lift_for false.
End ArithmeticSupportedReplacement.
Print Assumptions ArithmeticSupportedReplacement.from_witness.
Print Assumptions ArithmeticSupportedReplacement.fresh_from_witness.
Print Assumptions ArithmeticSupportedReplacement.lift_entry.
Print Assumptions ArithmeticSupportedReplacement.fresh_lift.
