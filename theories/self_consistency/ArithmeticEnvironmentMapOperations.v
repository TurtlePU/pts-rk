(** Construct actual map nodes and complete a shifted entry square in fixed
    carriers. Every endpoint bound is numeric; no target success is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticShiftCompletion ArithmeticInterchangeCarrier ArithmeticEnvironmentMapProgram ArithmeticEnvironmentMapConstructors ArithmeticEnvironmentMapSetup.
Module ArithmeticEnvironmentMapOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Definition env_field G P E F i (H:derives G (envshift P E F)) : derives G (Le (nth i [E;F] Zero) (worker_bound P)).
Proof. apply reflects;exact (field_bound G (worker_table P) (Succ (worker_bound P)) Natural [E;F] i H). Defined.
Definition head_bound G P k E F (HM:derives G (conditions P))
 (HK:derives G (Le k (worker_bound P))) (HE:derives G (Le E (worker_bound P))) (HF:derives G (Le F (worker_bound P))) :
 derives G (Le (ArithmeticEnvironmentMapProgram.query k E F) (map_bound P)).
Proof. eapply transitive;[|exact (map_capacity G P HM)].
 apply pair_monotone;[apply reflexive|];apply pair_monotone;[exact HK|];
 apply pair_monotone;[exact HE|];apply pair_monotone;[exact HF|apply reflexive]. Defined.
Definition empty G P k (HM:derives G (conditions P))
 (HK:derives G (Le k (worker_bound P))) (HE:derives G (Le (atom GEmpty) (worker_bound P))) :
 derives G (mapped P k (atom GEmpty) (atom GEmpty)).
Proof. eapply ArithmeticEnvironmentMapConstructors.empty;[exact (map_model G P HM)|eapply head_bound;eassumption]. Defined.
Definition extension G P k E F a b (HM:derives G (conditions P))
 (HK:derives G (Le k (worker_bound P)))
 (HE:derives G (Le (binary GExtend E a) (worker_bound P))) (HF:derives G (Le (binary GExtend F b) (worker_bound P)))
 (HP:derives G (mapped P k E F)) (HS:derives G (shifted P k a b)) :
 derives G (mapped P k (binary GExtend E a) (binary GExtend F b)).
Proof. eapply ArithmeticEnvironmentMapConstructors.extension;[exact (map_model G P HM)|exact HP|exact HS|eapply head_bound;eassumption]. Defined.
Definition export G P op xs (HM:derives G (conditions P))
 (H:derives G (fact (syntax_table P) (Succ (syntax_bound P)) op xs)) :
 derives G (fact (completion_table P) (Succ (completion_bound P)) op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact (syntax_capacity G P HM)|exact (original_model G P HM)|exact (completion_model G P HM)|exact H]. Defined.
Definition square G P k a b u v (HM:derives G (conditions P))
 (HK:derives G (Le (Succ k) (worker_bound P))) (HU:derives G (Le u (worker_bound P))) (HV:derives G (Le v (worker_bound P)))
 (HS:derives G (shifted P k a b))
 (HL:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;a;u]))
 (HR:derives G (fact (syntax_table P) (Succ (syntax_bound P)) Shift [Zero;b;v])) : derives G (shifted P (Succ k) u v).
Proof. eapply ArithmeticShiftCompletion.shift_complete;[exact (completion_model G P HM)|apply zero|exact HS| | |].
 - exact (export G P Shift [Zero;b;v] HM HR).
 - exact (export G P Shift [Zero;a;u] HM HL).
 - eapply ArithmeticInterchangeCarrier.head_bound;[exact (completion_capacity G P HM)|exact HK|exact HU|exact HV].
Defined.
End ArithmeticEnvironmentMapOperations.
Print Assumptions ArithmeticEnvironmentMapOperations.square.
Print Assumptions ArithmeticEnvironmentMapOperations.extension.
