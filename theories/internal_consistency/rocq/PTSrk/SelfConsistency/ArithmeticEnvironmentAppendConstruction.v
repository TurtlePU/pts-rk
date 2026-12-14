(** Construct append's empty and extension cases with original output scope,
    using only supplied finite models and explicit numeric covers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticPairEnvelope ArithmeticCallBounds ArithmeticFactTransport ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryConstructors ArithmeticHereditaryCarrier ArithmeticModelCarrier ArithmeticOffsetEnvironmentProgram ArithmeticOffsetEnvironmentConstructors ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendBounds ArithmeticEnvironmentAppendSyntax ArithmeticCallCongruence.
Module ArithmeticEnvironmentAppendConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFactTransport.ArithmeticFactTransport ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentAppendSetup.ArithmeticEnvironmentAppendSetup ArithmeticEnvironmentAppendBounds.ArithmeticEnvironmentAppendBounds ArithmeticEnvironmentAppendSyntax.ArithmeticEnvironmentAppendSyntax.
Definition source_field G P n k E j (HF:derives G (source_scoped P n k E)) : derives G (Le (nth j [n;k;E] Zero) (source_bound P)).
Proof. apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) (slot EnvScope) [n;k;E] j HF). Defined.
Definition export_scope G P n k E (HM:derives G (conditions P)) (HF:derives G (source_scoped P n k E)) : derives G (scoped P n k E).
Proof. exact (ArithmeticHereditaryCarrier.two_model_fact G (source_bound P) (target_bound P) (base_bound P) (completion_bound P) (base_table P) (completion_table P) (source_table P) (target_table P) EnvScope [n;k;E]
 (worker_cover G P HM) (syntax_cover G P HM) (base_model G P HM) (completion_model G P HM) (source_model G P HM) (target_model G P HM) HF). Defined.
Definition empty G P l E n (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (HI:derives G (Le (atom GEmpty) (source_bound P))) : derives G (certificate P l E n Zero (atom GEmpty)).
Proof.
 pose proof (base_envelope G (source_bound P) E (source_field G P n l E 2 HE)) as HB.
 eapply introduce;[exact HB| |].
 - eapply ArithmeticOffsetEnvironmentConstructors.append_empty;[exact (append_model G P HM)|].
   eapply transitive;[eapply append_head;[exact (source_field G P n l E 2 HE)|exact HI|exact HB]|exact (append_cover G P HM)].
 - eapply transport;[|exact (export_scope G P n l E HM HE)].
   split;[apply eq_reflexivity|split;[apply symmetry,arithmetic,addition_zero|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition extension G P l E n k I a F (HM:derives G (conditions P)) (HE:derives G (source_scoped P n l E))
 (HK:derives G (Le (Succ k) (source_bound P))) (HI:derives G (Le (binary GExtend I a) (source_bound P)))
 (HB:derives G (envelope (exponent (source_bound P) I) F)) (HP:derives G (appended P E I F))
 (HC:derives G (scoped P n (Add l k) F))
 (HA:derives G (fact (base_table P) (Succ (base_bound P)) Scope [n;a])) :
 derives G (certificate P l E n (Succ k) (binary GExtend I a)).
Proof.
 pose proof (extension_envelope G (source_bound P) I a F HB) as HF.
 eapply introduce;[exact HF| |].
 - eapply ArithmeticOffsetEnvironmentConstructors.append_extension;[exact (append_model G P HM)|exact HP|].
   eapply transitive;[eapply append_head;[exact (source_field G P n l E 2 HE)|exact HI|exact HF]|exact (append_cover G P HM)].
 - eapply transport;[|eapply ArithmeticHereditaryConstructors.scope_extension;[exact (target_model G P HM)|exact HC| |]].
   + split;[apply eq_reflexivity|split;[apply symmetry,arithmetic,addition_successor|split;[apply eq_reflexivity|exact tt]]].
   + exact (ArithmeticModelCarrier.original_fact G (base_bound P) (completion_bound P) (base_table P) (completion_table P) Scope [n;a] (syntax_cover G P HM) (base_model G P HM) (completion_model G P HM) HA).
   + eapply transitive;[|exact (target_cover G P HM)].
     eapply left_equality;[|eapply scope_head;[exact HI|exact (source_field G P n l E 0 HE)|exact (source_field G P n l E 1 HE)|exact HK|exact HF]].
     apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
     apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|].
     apply ArithmeticCallCongruence.pair_equal;[apply arithmetic,addition_successor|apply eq_reflexivity].
Defined.
End ArithmeticEnvironmentAppendConstruction.
Print Assumptions ArithmeticEnvironmentAppendConstruction.empty.
Print Assumptions ArithmeticEnvironmentAppendConstruction.extension.
