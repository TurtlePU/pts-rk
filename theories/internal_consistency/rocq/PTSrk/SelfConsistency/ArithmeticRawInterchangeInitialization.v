(** Initialize the full induction state from an ordinary scoped environment and its actual raw binder map. The beta interchange theorem assumes neither iterated representations nor alignment certificates. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds ArithmeticCallSyntax ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticNumericEnvelopes ArithmeticNumericSlack ArithmeticNaturalTotality ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations ArithmeticRawInterchangeBinder ArithmeticRawInterchangeSelected ArithmeticRawSubstitutionInterchange ArithmeticRawIteratedEnvironment ArithmeticRawReplacementProgram ArithmeticRawReplacementTotalSetup ArithmeticIteratedEnvironmentSetup ArithmeticIteratedEnvironmentConstruction ArithmeticIteratedEnvironmentZero.
Module ArithmeticRawInterchangeInitialization.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticAdditionOrder.ArithmeticAdditionOrder ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes ArithmeticNumericSlack.ArithmeticNumericSlack ArithmeticNaturalTotality.ArithmeticNaturalTotality ArithmeticShiftEnvelopes.ArithmeticShiftEnvelopes ArithmeticShiftNodeEnvelopes.ArithmeticShiftNodeEnvelopes ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRawInterchangeSetup.ArithmeticRawInterchangeSetup ArithmeticRawInterchangeSyntax.ArithmeticRawInterchangeSyntax ArithmeticRawInterchangeOperations.ArithmeticRawInterchangeOperations.
Definition zero_scope_value G P n k E L (HM:derives G (conditions P))
 (HR:derives G (represented P Zero E L))
 (HS:derives G (env_scoped P (Add n Zero) (Add k Zero) L)) :
 derives G (env_scoped P (Add n Zero) (Add k Zero) E).
Proof.
 eapply transport;[|exact HS];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]].
 exact (ArithmeticIteratedEnvironmentZero.zero_identity G (ArithmeticRawReplacementTotalSetup.environments (total P)) E L
 (ArithmeticRawReplacementTotalSetup.environment_conditions G (total P) (total_conditions G P HM)) HR).
Defined.
Definition zero_scope G P n k E (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) :
 derives G (env_scoped P (Add n Zero) (Add k Zero) E).
Proof.
 pose proof (renaming _ _ Datatypes.S HM) as PM;rewrite conditions_rename in PM.
 eapply ex_elim;[exact (ArithmeticIteratedEnvironmentConstruction.construct G (ArithmeticRawReplacementTotalSetup.environments (total P)) Zero n k E
 (ArithmeticRawReplacementTotalSetup.environment_conditions G (total P) (total_conditions G P HM)) (ArithmeticOrderDeductions.zero _ _) HE)|].
 unfold shift_formula;rewrite env_scoped_rename;cbn [rename_term].
 eapply zero_scope_value;[relax PM|eapply and_left;eapply and_right;apply here|eapply and_right;eapply and_right;apply here].
Defined.
Definition initialize G P n k E D (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E))
 (HB:derives G (Le (Succ Zero) (ArithmeticRawReplacementTotalSetup.source_bound (total P))))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D])) :
 derives G (ArithmeticRawInterchangeBinder.state P n k E Zero E (lifted D)).
Proof.
 assert (HR:derives G (represented P Zero E E)) by
 (exact (ArithmeticIteratedEnvironmentZero.zero_fact G (ArithmeticRawReplacementTotalSetup.environments (total P)) n k E
 (ArithmeticRawReplacementTotalSetup.environment_conditions G (total P) (total_conditions G P HM)) HE)).
 pose proof (ArithmeticRawIteratedEnvironment.advance G (total P) Zero n k E E D (total_conditions G P HM) HB HE HR HF) as HFstate.
 assert (SF:derives G (env_scoped P (Succ (Add n Zero)) (Succ (Add k Zero)) (lifted D))) by (eapply and_right;exact HFstate).
 apply and_intro;[exact HR|apply and_intro;[exact (zero_scope G P n k E HM HE)|]].
 apply and_intro;[eapply and_left;exact HFstate|apply and_intro;[exact SF|apply and_intro]].
 - exact (map_zero G P E D HM HF (env_raw_field G P _ _ _ 2 SF)).
 - exact (ArithmeticRawInterchangeSelected.base G P D HM (env_field G P _ _ _ 2 SF)).
Defined.
Definition beta G P n k E D u t s x h w y (HM:derives G (conditions P))
 (HE:derives G (base_scoped P n k E)) (HU:derives G (source P k u))
 (HS:derives G (input P Scope [Succ k;t]))
 (HI:derives G (input P Substitute [Zero;u;t;s]))
 (HF:derives G (raw P ArithmeticRawReplacementProgram.Map [E;D]))
 (HL:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;s;x]))
 (HJ:derives G (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;h]))
 (HW:derives G (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;w]))
 (HO:derives G (target P Substitute [Zero;w;h;y])) : derives G (Eq y x).
Proof.
 assert (HB:derives G (Le (Succ Zero) (ArithmeticRawReplacementTotalSetup.source_bound (total P)))) by
 (eapply transitive;[apply successor_monotone,ArithmeticOrderDeductions.zero|eapply transitive;[exact (input_field G P Scope [Succ k;t] 0 HS)|exact (ArithmeticRawInterchangeSetup.input_cover G P HM)]]).
 pose proof (initialize G P n k E D HM HE HB HF) as ST.
 eapply (ArithmeticRawSubstitutionInterchange.interchange G P t n k E Zero E (lifted D) u w s x h y);
 [exact HM|exact HE| | | | | | | | |exact HI| | | |exact HO].
 - eapply transport;[|exact HU];split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
 - eapply transport;[|exact HS];split;[apply successor,symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]].
 - eapply and_left;exact ST.
 - eapply and_left;eapply and_right;exact ST.
 - eapply and_left;do 2 eapply and_right;exact ST.
 - eapply and_left;do 3 eapply and_right;exact ST.
 - eapply and_left;do 4 eapply and_right;exact ST.
 - do 5 eapply and_right;exact ST.
 - eapply transport;[|exact HL];split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HJ];split;[apply successor,symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HW];split;[apply symmetry;apply arithmetic,addition_zero|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition sentence:=ArithmeticQuantifierBlocks.alls 40
 (let Q:=ArithmeticIteratedEnvironmentSetup.IteratedEnvironmentParameters (Var 39) (Var 38) (Var 37) (Var 36) (Var 35) (Var 34) (Var 33) (Var 32) (Var 31) (Var 30) (Var 29) (Var 28) (Var 27) (Var 26) (Var 25) (Var 24) (Var 23) in
 let T:=ArithmeticRawReplacementTotalSetup.RawReplacementTotalParameters Q (Var 22) (Var 21) (Var 20) in
 let P:=RawInterchangeParameters T (Var 19) (Var 18) (Var 17) (Var 16) (Var 15) (Var 14) (Var 13) (Var 12) (Var 11) in
 let n:=Var 10 in
 let k:=Var 9 in
 let E:=Var 8 in
 let D:=Var 7 in
 let u:=Var 6 in
 let t:=Var 5 in
 let s:=Var 4 in
 let x:=Var 3 in
 let h:=Var 2 in
 let w:=Var 1 in
 let y:=Var 0 in
 Imp (conditions P) (Imp (base_scoped P n k E) (Imp (source P k u)
 (Imp (input P Scope [Succ k;t]) (Imp (input P Substitute [Zero;u;t;s])
 (Imp (raw P ArithmeticRawReplacementProgram.Map [E;D])
 (Imp (raw P ArithmeticRawReplacementProgram.Replace [n;E;s;x])
 (Imp (raw P ArithmeticRawReplacementProgram.Replace [Succ n;lifted D;t;h])
 (Imp (raw P ArithmeticRawReplacementProgram.Replace [n;E;u;w])
 (Imp (target P Substitute [Zero;w;h;y]) (Eq y x))))))))))).
Definition universal : derives [] sentence.
Proof. unfold sentence;do 40 apply all_intro;do 10 apply imp_intro;eapply beta;
[apply under,under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,under,here|apply under,under,under,under,under,under,here|apply under,under,under,under,under,here|apply under,under,under,under,here|apply under,under,under,here|apply under,under,here|apply under,here|apply here].
Defined.

End ArithmeticRawInterchangeInitialization.
