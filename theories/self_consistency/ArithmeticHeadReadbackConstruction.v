(** Actual head-readback construction in one explicitly bounded enlargement. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticFormulaActions
 ArithmeticPairEnvelope ArithmeticCallEnvelope ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeModelCarrier ArithmeticEnvironmentInsertionBounds ArithmeticWeakReadbackConstructors
 ArithmeticHeadReadbackEnvelope ArithmeticHeadReadbackOutput.
Module ArithmeticHeadReadbackConstruction.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCallBounds.ArithmeticCallBounds ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticPairEnvelope.ArithmeticPairEnvelope ArithmeticCallEnvelope.ArithmeticCallEnvelope
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
 ArithmeticHeadReadbackEnvelope.ArithmeticHeadReadbackEnvelope ArithmeticHeadReadbackOutput.ArithmeticHeadReadbackOutput.
Definition export G B N M R m T U op xs (HN:derives G (Le N B)) (HC:derives G (Le (limit B) M))
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model M R m U (Succ M)))
 (HF:derives G (fact T (Succ N) op xs)) : derives G (fact U (Succ M) op xs).
Proof.
 eapply ArithmeticRelativeModelCarrier.normalized_fact;
 [eapply transitive;[exact HN|eapply transitive;[apply cover|exact HC]]|apply reflexive|
 apply ArithmeticEnvironmentInsertionBounds.same_external|exact MT|exact MU|exact HF].
Defined.
Definition identity G B N M R m T U n t d v (HN:derives G (Le N B)) (HC:derives G (Le (limit B) M))
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model M R m U (Succ M)))
 (HR:derives G (fact T (Succ N) ReadN [n;t;d;v])) : derives G (certificate B M U n t Zero v).
Proof.
 eapply introduce;[|exact (export G B N M R m T U ReadN [n;t;d;v] HN HC MT MU HR)].
 apply input;eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (slot ReadN) [n;t;d;v] 2 HR)|exact HN].
Defined.
Definition step G B N M R m T U n t w s j v
 (HN:derives G (Le N B)) (HC:derives G (Le (limit B) M))
 (MT:derives G (model N R m T (Succ N))) (MU:derives G (model M R m U (Succ M)))
 (HW:derives G (fact T (Succ N) WeakTarget [n;t;w;s]))
 (HJ:derives G (Le (Succ j) B)) (HV:derives G (Le v B))
 (HR:derives G (certificate B M U n s j v)) : derives G (certificate B M U n t (Succ j) v).
Proof.
 pose proof (export G B N M R m T U WeakTarget [n;t;w;s] HN HC MT MU HW) as HE.
 assert (Bn:derives G (Le n B)) by (eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (slot WeakTarget) [n;t;w;s] 0 HW)|exact HN]).
 assert (Bt:derives G (Le t B)) by (eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (slot WeakTarget) [n;t;w;s] 1 HW)|exact HN]).
 assert (Bw:derives G (Le w B)) by (eapply transitive;[apply reflects;exact (field_bound G T (Succ N) (slot WeakTarget) [n;t;w;s] 2 HW)|exact HN]).
 pose proof (renaming _ _ S MU) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ S HE) as PW;rewrite fact_rename in PW;cbn [map rename_term] in PW.
 pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
 pose proof (renaming _ _ S HJ) as PJ;cbn [rename_formula rename_term] in PJ.
 pose proof (renaming _ _ S HV) as PV;cbn [rename_formula] in PV.
 pose proof (renaming _ _ S Bn) as PN;cbn [rename_formula] in PN.
 pose proof (renaming _ _ S Bt) as PT;cbn [rename_formula] in PT.
 pose proof (renaming _ _ S Bw) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact HR|].
 unfold shift_formula;rewrite certificate_rename;cbn [rename_term].
 match goal with |-derives ?C _=>assert (ED:derives C
 (envelope (exponent (shift_term B) (Succ (shift_term j))) (binary CConversion (shift_term w) (Var 0)))) end.
 { apply ArithmeticHeadReadbackEnvelope.step;[apply under;exact PB|eapply and_left;eapply and_right;apply here]. }
 eapply introduce;[exact ED|].
 eapply ArithmeticWeakReadbackConstructors.expand;
 [apply under;exact PM|apply under;exact PW|eapply and_right;eapply and_right;apply here|].
 eapply transitive;[eapply head_bound;[apply under;exact PJ|apply under;exact PN|apply under;exact PT|apply under;exact PV|exact ED]|apply under;exact PC].
Defined.
End ArithmeticHeadReadbackConstruction.
Print Assumptions ArithmeticHeadReadbackConstruction.identity.
Print Assumptions ArithmeticHeadReadbackConstruction.step.
