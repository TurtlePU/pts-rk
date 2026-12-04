(** Original source fields and bounded target inputs fit the fixed transport
    carriers. Constructor children inherit their parent's input bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCallBounds ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticHereditaryNaturalitySetup ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax ArithmeticWorkerConstructionOperations.
Module ArithmeticWorkerConstructionBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup ArithmeticWorkerConstructionSyntax.ArithmeticWorkerConstructionSyntax.
Definition source_field G P op xs j (HM:derives G (conditions P))
 (HF:derives G (fact (worker_table P) (Succ (worker_bound P)) (slot op) xs)) : derives G (Le (nth j xs Zero) (range_bound P)).
Proof. eapply transitive;[exact (ArithmeticWorkerConstructionOperations.source_field G P op xs j HF)|exact (ArithmeticWorkerConstructionOperations.source_worker_cover G P HM)]. Defined.
Definition successor_bound G P x (HM:derives G (conditions P)) (HX:derives G (Le x (worker_bound P))) : derives G (Le (Succ x) (range_bound P)).
Proof. eapply transitive;[apply successor_monotone;exact HX|apply forget_successor;exact (source_ambient_cover G P HM)]. Defined.
Definition two_successors G P x (HM:derives G (conditions P)) (HX:derives G (Le x (worker_bound P))) : derives G (Le (Succ (Succ x)) (range_bound P)).
Proof. eapply transitive;[apply successor_monotone,successor_monotone;exact HX|exact (source_ambient_cover G P HM)]. Defined.
Definition scope_query G P n t (HM:derives G (conditions P)) (HN:derives G (Le n (range_bound P))) (HT:derives G (Le t (range_bound P))) : derives G (Le (invoke Scope [n;t]) (ArithmeticHereditaryNaturalitySetup.completion_bound (transport P))).
Proof. eapply transitive;[|exact (sort_scope_cover G P HM)];apply pair_monotone;[apply reflexive|apply pair_monotone;[exact HN|apply pair_monotone;[exact HT|apply reflexive]]]. Defined.
Definition first_child G P tag a b (HB:derives G (Le (binary tag a b) (range_bound P))) : derives G (Le a (range_bound P)).
Proof. eapply transitive;[apply forget_successor,first_bound|exact HB]. Defined.
Definition second_child G P tag a b (HB:derives G (Le (binary tag a b) (range_bound P))) : derives G (Le b (range_bound P)).
Proof. eapply transitive;[apply forget_successor,second_bound|exact HB]. Defined.
End ArithmeticWorkerConstructionBounds.
Print Assumptions ArithmeticWorkerConstructionBounds.source_field.
