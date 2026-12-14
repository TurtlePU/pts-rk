(** Construct pointwise offset environments and their ORIGINAL scope facts
    in fixed carriers, retaining the source-dependent output envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticPairEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticEnvironmentShiftBounds ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftEnvelopes ArithmeticOffsetScope ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentConstructors ArithmeticOffsetEnvironmentBounds ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.
Module ArithmeticOffsetEnvironmentConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticOffsetEnvironmentSetup.ArithmeticOffsetEnvironmentSetup ArithmeticOffsetEnvironmentSyntax.ArithmeticOffsetEnvironmentSyntax.
Definition empty G P d n (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HN:derives G (Le n (source_bound P))) (HE:derives G (Le (atom GEmpty) (source_bound P))) : derives G (certificate P d n Zero (atom GEmpty)).
Proof.
 pose proof (ArithmeticEnvironmentShiftBounds.empty_envelope G (Add (base_bound P) (base_bound P)) (source_bound P)) as HB.
 eapply introduce;[exact HB| |].
 - apply (ArithmeticOffsetEnvironmentConstructors.empty G (map_bound P) (offset_table P) (Succ (offset_bound P)) (map_table P) d (mapping_model G P HM)).
   eapply transitive;[eapply ArithmeticOffsetEnvironmentBounds.map_head;
    [apply ArithmeticOffsetEnvironmentBounds.offset_field;exact HD|apply ArithmeticOffsetEnvironmentBounds.source_field;exact HE|exact HB]|exact (map_cover G P HM)].
 - apply (ArithmeticHereditaryConstructors.scope_empty G (target_bound P) (completion_table P) (Succ (completion_bound P)) (target_table P) (Add n d) (target_model G P HM)).
   eapply transitive;[eapply ArithmeticEnvironmentShiftBounds.scope_head;
    [apply ArithmeticOffsetEnvironmentBounds.source_field;exact HE|exact (ArithmeticOffsetEnvironmentBounds.length_field G _ _ _ _ HN HD)|apply zero|exact HB]|exact (target_cover G P HM)].
Defined.
Definition extension G P d n k E a F u (HM:derives G (conditions P)) (HD:derives G (Le d (base_bound P)))
 (HN:derives G (Le n (source_bound P))) (HK:derives G (Le (Succ k) (source_bound P)))
 (HE:derives G (Le (binary GExtend E a) (source_bound P)))
 (HB:derives G (envelope (exponent P E) F)) (HP:derives G (mapped P d E F))
 (HC:derives G (scoped P (Add n d) k F))
 (HA:derives G (fact (base_table P) (Succ (base_bound P)) Scope [n;a]))
 (HV:derives G (envelope (ArithmeticOffsetShiftEnvelopes.exponent d n a) u))
 (HS:derives G (ArithmeticOffsetShiftCoherenceSetup.renamed (offset_parameters P) Zero d a u)) :
 derives G (certificate P d n (Succ k) (binary GExtend E a)).
Proof.
 pose proof (ArithmeticOffsetEnvironmentBounds.length_field G _ _ _ _ HN HD) as Hsum.
 pose proof (ArithmeticEnvironmentShiftBounds.extended_envelope G (Add (base_bound P) (base_bound P)) (source_bound P) (Add n d) E a F u Hsum HB HV) as HF.
 eapply introduce;[exact HF| |].
 - eapply ArithmeticOffsetEnvironmentConstructors.extension;[exact (mapping_model G P HM)|exact HP|exact HS|].
   eapply transitive;[eapply ArithmeticOffsetEnvironmentBounds.map_head;
    [apply ArithmeticOffsetEnvironmentBounds.offset_field;exact HD|apply ArithmeticOffsetEnvironmentBounds.source_field;exact HE|exact HF]|exact (map_cover G P HM)].
 - eapply ArithmeticHereditaryConstructors.scope_extension;[exact (target_model G P HM)|exact HC| |].
   + exact (ArithmeticOffsetScope.scope_offset G (offset_parameters P) (base_bound P) (base_table P) n Zero d a u
      (coherence G P HM) (base_model G P HM) (offset_cover G P HM) (scope_cover G P HM) HD (zero G n) HA HS).
   + eapply transitive;[eapply ArithmeticEnvironmentShiftBounds.scope_head;
      [apply ArithmeticOffsetEnvironmentBounds.source_field;exact HE|exact Hsum|apply ArithmeticOffsetEnvironmentBounds.source_field;exact HK|exact HF]|exact (target_cover G P HM)].
Defined.
End ArithmeticOffsetEnvironmentConstruction.
Print Assumptions ArithmeticOffsetEnvironmentConstruction.empty.
Print Assumptions ArithmeticOffsetEnvironmentConstruction.extension.
