(** Close a bounded context-lookup map under a binder. The original
    source-context scopes supply every intermediate offset witness. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax ArithmeticIndexOffset ArithmeticLookupViews ArithmeticContextViews ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupOperations ArithmeticOffsetLookupValues.
Module ArithmeticOffsetLookupExtension.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticOffsetSubstitutionSetup.ArithmeticOffsetSubstitutionSetup ArithmeticOffsetSubstitutionSyntax.ArithmeticOffsetSubstitutionSyntax ArithmeticOffsetLookupSyntax.ArithmeticOffsetLookupSyntax ArithmeticOffsetLookupOperations.ArithmeticOffsetLookupOperations ArithmeticOffsetLookupValues.ArithmeticOffsetLookupValues.
Definition successor_case G P B R W T n D E k d A1 i a j b
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (SC:derives G (fact R (Succ B) Context [n;D]))
 (Sa:derives G (fact (source_table P) (Succ (source_bound P)) Scope [Succ n;a]))
 (HI:derives G (ArithmeticIndexOffset.offset (Succ k) d i j)) (Hb:derives G (offset P (Succ k) d a b))
 (HP:derives G (mapped P B R W T D E k d)) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W)) (BJ:derives G (Le j (Add B (source_bound P))))
 (HV:derives G (ArithmeticLookupViews.successor_view B R D i a)) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A1;j;b]).
Proof.
 pose proof (push 2 (B) G _ HM) as PHM;unfold raise in PHM;rewrite ready_rename in PHM;cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (push 2 (B) G _ HK) as PHK;unfold raise in PHK;cbn [map rename_term] in PHK;try rewrite !binary_rename in PHK.
 pose proof (push 2 (B) G _ HD) as PHD;unfold raise in PHD;cbn [map rename_term] in PHD;try rewrite !binary_rename in PHD.
 pose proof (push 2 (B) G _ SC) as PSC;unfold raise in PSC;rewrite fact_rename in PSC;cbn [map rename_term] in PSC;try rewrite !binary_rename in PSC.
 pose proof (push 2 (B) G _ Sa) as PSa;unfold raise in PSa;rewrite fact_rename in PSa;cbn [map rename_term] in PSa;try rewrite !binary_rename in PSa.
 pose proof (push 2 (B) G _ HI) as PHI;unfold raise in PHI;rewrite ArithmeticIndexOffset.offset_rename in PHI;cbn [map rename_term] in PHI;try rewrite !binary_rename in PHI.
 pose proof (push 2 (B) G _ Hb) as PHb;unfold raise in PHb;rewrite offset_rename in PHb;cbn [map rename_term] in PHb;try rewrite !binary_rename in PHb.
 pose proof (push 2 (B) G _ HP) as PHP;unfold raise in PHP;rewrite mapped_rename in PHP;cbn [map rename_term] in PHP;try rewrite !binary_rename in PHP.
 pose proof (push 2 (B) G _ CA) as PCA;unfold raise in PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA;try rewrite !binary_rename in PCA.
 pose proof (push 2 (B) G _ BJ) as PBJ;unfold raise in PBJ;cbn [map rename_term] in PBJ;try rewrite !binary_rename in PBJ.
 pose proof (push 2 B G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite head_limit_rename in PHC.
 unfold ArithmeticLookupViews.successor_view in HV.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact HV].
 unfold raise;rewrite fact_rename;cbn [map rename_term];rewrite binary_rename.
 match goal with |-derives ?C _=>
 assert (HL:derives C (fact (up 2 R) (Succ (up 2 B)) Lookup [up 2 D;Var 0;Var 1]))
 by (eapply and_left;eapply and_right;apply here);
 assert (HS:derives C (fact (up 2 R) (Succ (up 2 B)) Shift [Zero;Var 1;up 2 a]))
 by (eapply and_right;eapply and_right;apply here) end.
 eapply (successor_value _ (up_parameters 2 P) (up 2 B) (up 2 R) (up 2 W) (up 2 T)
 (up 2 n) (up 2 D) (up 2 E) (up 2 k) (up 2 d) (up 2 A1) (up 2 i) (up 2 a) (up 2 j) (up 2 b) (Var 0) (Var 1));
 [relax PHM|relax PHK|relax PHD| |relax PSa|exact HS|exact HL|
  eapply and_left;apply here|relax PHI|relax PHb|relax PHP|relax PCA|relax PHC|relax PBJ].
 eapply lookup_scope;[relax PHM|relax PSC|exact HL].
Defined.
Definition point_value G P B R W T n D E k d A A1 i a j b
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (SC:derives G (fact R (Succ B) Context [n;D]))
 (SC1:derives G (fact R (Succ B) Context [Succ n;binary GExtend D A]))
 (SA:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;A]))
 (HA:derives G (offset P k d A A1)) (HP:derives G (mapped P B R W T D E k d))
 (CE:derives G (fact T (Succ W) Code [E])) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W))
 (HL:derives G (fact R (Succ B) Lookup [binary GExtend D A;i;a]))
 (HI:derives G (ArithmeticIndexOffset.offset (Succ k) d i j)) (Hb:derives G (offset P (Succ k) d a b)) :
 derives G (fact T (Succ W) Lookup [binary GExtend E A1;j;b]).
Proof.
 pose proof (lookup_scope G P B R W T (Succ n) (binary GExtend D A) i a HM SC1 HL) as Sa.
 pose proof (index_bound G P B R (binary GExtend D A) (Succ k) d i a j HD HL HI) as BJ.
 eapply or_elim;[exact (ArithmeticLookupViews.lookup_view G B R D A i a (source_model G P B R W T HM) HL)| |].
 - eapply zero_value;
   [relax HM|relax HK|relax HD|relax SA|relax Sa|eapply and_right;apply here|
    eapply and_left;apply here|relax HA|relax HI|relax Hb|relax CE|relax HC].
 - eapply successor_case;
   [relax HM|relax HK|relax HD|relax SC|relax Sa|relax HI|relax Hb|relax HP|relax CA|relax HC|relax BJ|apply here].
Defined.
Definition extension G P B R W T n D E k d A A1
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (SC:derives G (fact R (Succ B) Context [n;D]))
 (SC1:derives G (fact R (Succ B) Context [Succ n;binary GExtend D A]))
 (SA:derives G (fact (source_table P) (Succ (source_bound P)) Scope [n;A]))
 (HA:derives G (offset P k d A A1)) (HP:derives G (mapped P B R W T D E k d))
 (CE:derives G (fact T (Succ W) Code [E])) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W)) :
 derives G (mapped P B R W T (binary GExtend D A) (binary GExtend E A1) (Succ k) d).
Proof.
 pose proof (push 4 (bound P B) G _ HM) as PHM;unfold raise in PHM;rewrite ready_rename in PHM;cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (push 4 (bound P B) G _ HK) as PHK;unfold raise in PHK;cbn [map rename_term] in PHK;try rewrite !binary_rename in PHK.
 pose proof (push 4 (bound P B) G _ HD) as PHD;unfold raise in PHD;cbn [map rename_term] in PHD;try rewrite !binary_rename in PHD.
 pose proof (push 4 (bound P B) G _ SC) as PSC;unfold raise in PSC;rewrite fact_rename in PSC;cbn [map rename_term] in PSC;try rewrite !binary_rename in PSC.
 pose proof (push 4 (bound P B) G _ SC1) as PSC1;unfold raise in PSC1;rewrite fact_rename in PSC1;cbn [map rename_term] in PSC1;try rewrite !binary_rename in PSC1.
 pose proof (push 4 (bound P B) G _ SA) as PSA;unfold raise in PSA;rewrite fact_rename in PSA;cbn [map rename_term] in PSA;try rewrite !binary_rename in PSA.
 pose proof (push 4 (bound P B) G _ HA) as PHA;unfold raise in PHA;rewrite offset_rename in PHA;cbn [map rename_term] in PHA;try rewrite !binary_rename in PHA.
 pose proof (push 4 (bound P B) G _ HP) as PHP;unfold raise in PHP;rewrite mapped_rename in PHP;cbn [map rename_term] in PHP;try rewrite !binary_rename in PHP.
 pose proof (push 4 (bound P B) G _ CE) as PCE;unfold raise in PCE;rewrite fact_rename in PCE;cbn [map rename_term] in PCE;try rewrite !binary_rename in PCE.
 pose proof (push 4 (bound P B) G _ CA) as PCA;unfold raise in PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA;try rewrite !binary_rename in PCA.
 pose proof (push 4 (bound P B) G _ HC) as PHC;unfold raise in PHC;cbn [rename_formula] in PHC;rewrite head_limit_rename in PHC.
 unfold mapped;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro.
 eapply point_value;
 [relax PHM|relax PHK|relax PHD|relax PSC|relax PSC1|relax PSA|relax PHA|relax PHP|relax PCE|relax PCA|relax PHC|
  apply under,under,here|apply under,here|apply here].
Defined.
Definition from_context G P B R W T n D E k d A A1
 (HM:derives G (ready P B R W T)) (HK:derives G (Le k n)) (HD:derives G (Le d (source_bound P)))
 (SC1:derives G (fact R (Succ B) Context [Succ n;binary GExtend D A]))
 (HA:derives G (offset P k d A A1)) (HP:derives G (mapped P B R W T D E k d))
 (CE:derives G (fact T (Succ W) Code [E])) (CA:derives G (fact T (Succ W) Code [A1]))
 (HC:derives G (Le (head_limit P B E A1) W)) :
 derives G (mapped P B R W T (binary GExtend D A) (binary GExtend E A1) (Succ k) d).
Proof.
 pose proof (renaming _ _ S HM) as PHM;rewrite ready_rename in PHM;cbn [map rename_term] in PHM;try rewrite !binary_rename in PHM.
 pose proof (renaming _ _ S HK) as PHK;cbn [map rename_term] in PHK;try rewrite !binary_rename in PHK.
 pose proof (renaming _ _ S HD) as PHD;cbn [map rename_term] in PHD;try rewrite !binary_rename in PHD.
 pose proof (renaming _ _ S SC1) as PSC1;rewrite fact_rename in PSC1;cbn [map rename_term] in PSC1;try rewrite !binary_rename in PSC1.
 pose proof (renaming _ _ S HA) as PHA;rewrite offset_rename in PHA;cbn [map rename_term] in PHA;try rewrite !binary_rename in PHA.
 pose proof (renaming _ _ S HP) as PHP;rewrite mapped_rename in PHP;cbn [map rename_term] in PHP;try rewrite !binary_rename in PHP.
 pose proof (renaming _ _ S CE) as PCE;rewrite fact_rename in PCE;cbn [map rename_term] in PCE;try rewrite !binary_rename in PCE.
 pose proof (renaming _ _ S CA) as PCA;rewrite fact_rename in PCA;cbn [map rename_term] in PCA;try rewrite !binary_rename in PCA.
 pose proof (renaming _ _ S HC) as PHC;cbn [rename_formula] in PHC;rewrite head_limit_rename in PHC.
 eapply ex_elim;[exact (ArithmeticContextViews.context_children G B R (Succ n) D A
 (source_model G P B R W T HM) SC1)|].
 unfold shift_formula;rewrite mapped_rename,!binary_rename.
 match goal with |-derives ?C _=>
 assert (EN:derives C (Eq (Var 0) (shift_term n))) by
 (apply symmetry;eapply imp_elim;[apply arithmetic,successor_injective|eapply and_left;eapply and_right;apply here]);
 assert (SC:derives C (fact (shift_term R) (Succ (shift_term B)) Context [shift_term n;shift_term D])) by
 (eapply two_equal;[exact EN|apply eq_reflexivity|eapply and_left;eapply and_right;eapply and_right;apply here]);
 assert (SA:derives C (fact (shift_term R) (Succ (shift_term B)) Scope [shift_term n;shift_term A])) by
 (eapply two_equal;[exact EN|apply eq_reflexivity|eapply and_right;eapply and_right;eapply and_right;apply here]) end.
 eapply (extension _ (rename_parameters S P));
 [relax PHM|relax PHK|relax PHD|exact SC|relax PSC1| |relax PHA|relax PHP|relax PCE|relax PCA|relax PHC].
 eapply source_fact;[relax PHM|exact SA].
Defined.
Definition universal : derives [] (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (All (Imp (ready (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)) (Var 10) (Var 9) (Var 8) (Var 7)) (Imp (Le (Var 3) (Var 6)) (Imp (Le (Var 2) (source_bound (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)))) (Imp (fact (Var 9) (Succ (Var 10)) Context [Succ (Var 6);binary GExtend (Var 5) (Var 1)]) (Imp (offset (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)) (Var 3) (Var 2) (Var 1) (Var 0)) (Imp (mapped (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)) (Var 10) (Var 9) (Var 8) (Var 7) (Var 5) (Var 4) (Var 3) (Var 2)) (Imp (fact (Var 7) (Succ (Var 8)) Code [(Var 4)]) (Imp (fact (Var 7) (Succ (Var 8)) Code [(Var 0)]) (Imp (Le (head_limit (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)) (Var 10) (Var 4) (Var 0)) (Var 8)) (mapped (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)) (Var 10) (Var 9) (Var 8) (Var 7) (binary GExtend (Var 5) (Var 1)) (binary GExtend (Var 4) (Var 0)) (Succ (Var 3)) (Var 2)))))))))))))))))))))))))))))))))))))))))))).
Proof. do 33 apply all_intro;do 9 apply imp_intro;eapply (from_context _ (OffsetSubstitutionParameters (ArithmeticOffsetShiftCoherenceSetup.OffsetShiftCoherenceParameters (Var 32) (Var 31) (Var 30) (Var 29) (Var 28)) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) (Var 22) (Var 21) (Var 20) (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11)) (Var 10) (Var 9) (Var 8) (Var 7) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 [apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.
End ArithmeticOffsetLookupExtension.
Print Assumptions ArithmeticOffsetLookupExtension.from_context.
Print Assumptions ArithmeticOffsetLookupExtension.universal.
