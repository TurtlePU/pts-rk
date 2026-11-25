(** The hidden classifier of a selected inner call comes from the saved
    declaration. Recover its two literal shifts and the original
    substitution/readback to the outer product, in the original observer. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticSelectedStampWitness
 ArithmeticOriginalApplicationOccurrences ArithmeticSelectedLambdaComparison ArithmeticSelectedVariableClassifier
 ArithmeticShiftNodeView ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent ArithmeticFusedSymbolicInnerApplication
 ArithmeticFusedSymbolicSelectedAlignment ArithmeticSourceModelWitnesses ArithmeticSubstitutionInterchangeConstruction ArithmeticShiftCancellation.
Module ArithmeticFusedSymbolicInnerClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs := (nat -> term).
Local Abbreviation pi := (binary TPi).
Local Abbreviation var := (unary TVar).
Local Abbreviation env := (binary GExtend).
Local Abbreviation raw P op fields := (fact (syntax_table P)(Succ(syntax_bound P)) op fields).
Local Abbreviation read := ArithmeticTypedSourcePackets.read.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation returned := ArithmeticFusedSymbolicInnerApplication.returned.
Local Abbreviation box := ArithmeticOccurrenceRouteSteps.copy_tables.
Local Ltac get H := first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition children G W R k A B U V (M:derives G (model W R (Succ W)))
 (whole:derives G (fact R (Succ W) Shift [k;pi A B;pi U V])):
 derives G (And (fact R (Succ W) Shift [k;A;U])(fact R (Succ W) Shift [Succ k;B;V])).
Proof.
 pose (both:=ArithmeticShiftNodeView.node_view G PiNode W R k A B (pi U V) M whole).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact both];unfold raise;cbn [rename_formula];rewrite !fact_rename.
 match goal with |-derives (?F::?J) _ => pose (parts:=here J F) end.
 pose proof (and_left _ _ _ parts) as Eq0;unfold up in Eq0;rewrite binary_rename in Eq0.
 apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;eapply and_right;exact parts]|
 eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact parts]];
 repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;eapply binary_first;exact Eq0|
 apply symmetry;eapply binary_second;exact Eq0].
Qed.
Definition chain P A B n x (v:fs) U V :=
 And (raw P Shift [Zero;A;v 0]) (And (raw P Shift [Succ Zero;B;v 1])
 (And (raw P Substitute [Zero;x;v 1;v 6]) (read P (Succ n)(v 6)(v 7)(pi U V)))).
Theorem at_return G X p s z n E A B c t U V v body r d w m u a
 (model0:derives G (conditions(obs X)))(copy:derives G (ArithmeticOccurrenceCopyDescent.models(box p)))
 (old:derives G (orig X (Succ n)(env E (pi A B))(var c) t (pi U V) v))
 (hit:derives G (returned p s z c Zero body r t (v 12) n d w m u a)):
 derives G (chain (obs X) A B n t v U V).
Proof.
 pose (parts:=and_left _ _ _ (and_right _ _ _ old)).
 pose (operator:=and_left _ _ _ parts).
 pose (num:=ArithmeticFusedSymbolicSelectedAlignment.source_number G (obs X)(Succ n)(env E (pi A B)) c
   (pi(v 0)(v 1))(box p) Zero model0 operator copy (and_left _ _ _ hit)).
 pose (shift:=ArithmeticSelectedVariableClassifier.variable_shift G (obs X) n E (pi A B) c (pi(v 0)(v 1)) model0 num operator).
 pose (two:=children G (syntax_bound(obs X))(syntax_table(obs X)) Zero A B (v 0)(v 1)(original_model _ _ model0) shift).
 apply and_intro;[get two|apply and_intro;[get two|apply and_intro;get parts]].
Qed.
End ArithmeticFusedSymbolicInnerClassifier.
Print Assumptions ArithmeticFusedSymbolicInnerClassifier.at_return.
