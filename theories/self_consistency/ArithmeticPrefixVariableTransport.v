(** Prefix-variable evidence follows the actual one-step Shift output.
    Both numeral witnesses are recovered from the original shift rules. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticDomainDeductions ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticCallSyntax ArithmeticShiftIndexView
 ArithmeticShiftIndexViewSyntax ArithmeticPrefixVariableSyntax ArithmeticPrefixVariableConstructors.
Module ArithmeticPrefixVariableTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticPrefixVariableSyntax.ArithmeticPrefixVariableSyntax.
Lemma order_rename f a b : rename_formula f (Le a b)=Le (rename_term f a) (rename_term f b). Proof. reflexivity. Qed.
Lemma successor_rename f a : rename_term f (Succ a)=Succ (rename_term f a). Proof. reflexivity. Qed.
Definition advance_point G B R L n D u A a i E v V
 (HM:derives G (model B R (Succ B)))
 (HP:derives G (point B R n D u A a i))
 (HE:derives G (fact R (Succ B) Code [E]))
 (HS:derives G (fact R (Succ B) Shift [Zero;A;V]))
 (HV:derives G (fact R (Succ B) Shift [Zero;u;v]))
 (HL:derives G (Le (invoke Lookup [binary GExtend D E;Succ i;V]) B))
 (BV:derives G (Le v L)) (BN:derives G (Le (Succ n) L)) :
 derives G (entry B R L (Succ n) (binary GExtend D E) v V).
Proof.
 assert (HView:derives G (ArithmeticShiftIndexViewSyntax.result B R Zero i v)).
 { eapply ArithmeticShiftIndexView.variable_view;[exact HM|eapply and_left;eapply and_right;exact HP|].
   eapply ArithmeticFactTransport.transport;[|exact HV].
   split;[apply eq_reflexivity|split;[eapply and_left;exact HP|split;[apply eq_reflexivity|exact tt]]]. }
 pose proof (push 2 B G _ HM) as PHM;unfold raise in PHM;rewrite model_rename in PHM;cbn [map] in PHM;rewrite ?binary_rename,?successor_rename in PHM.
 pose proof (push 2 B G _ HP) as PHP;unfold raise in PHP;rewrite point_rename in PHP;cbn [map] in PHP;rewrite ?binary_rename,?successor_rename in PHP.
 pose proof (push 2 B G _ HE) as PHE;unfold raise in PHE;rewrite fact_rename in PHE;cbn [map] in PHE;rewrite ?binary_rename,?successor_rename in PHE.
 pose proof (push 2 B G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?binary_rename,?successor_rename in PHS.
 pose proof (push 2 B G _ HL) as PHL;unfold raise in PHL;rewrite order_rename,ArithmeticCallSyntax.invoke_rename in PHL;cbn [map] in PHL;rewrite ?binary_rename,?successor_rename in PHL.
 pose proof (push 2 B G _ BV) as PBV;unfold raise in PBV;rewrite order_rename in PBV;cbn [map] in PBV;rewrite ?binary_rename,?successor_rename in PBV.
 pose proof (push 2 B G _ BN) as PBN;unfold raise in PBN;rewrite order_rename in PBN;cbn [map] in PBN;rewrite ?binary_rename,?successor_rename in PBN.
 eapply eliminate;[|exact HView].
 unfold raise;rewrite entry_rename,binary_rename;cbn [rename_term].
 eapply introduce;[relax PBV|relax PBN|].
 eapply ArithmeticPrefixVariableConstructors.shifted_point;
 [relax PHM|relax PHP|exact (here _ _)|relax PHE|relax PHS|relax PHL].
Defined.
Definition typed G B R W T L n D u A
 (HM:derives G (ArithmeticNormalizedFacts.model W R (Succ B) T (Succ W)))
 (HB:derives G (Le B W))
 (HD:derives G (ArithmeticNormalizedFacts.fact T (Succ W) ArithmeticNormalizedProgram.Wf [n;D]))
 (HE:derives G (entry B R L n D u A))
 (HH:derives G (Le (ArithmeticNormalizedProgram.query ArithmeticNormalizedProgram.Typing [n;D;u;A]) W)) :
 derives G (ArithmeticNormalizedFacts.fact T (Succ W) ArithmeticNormalizedProgram.Typing [n;D;u;A]).
Proof.
 pose proof (push 2 L G _ HM) as PHM;unfold raise in PHM;rewrite ArithmeticNormalizedFacts.model_rename in PHM;cbn [map] in PHM;rewrite ?successor_rename in PHM.
 pose proof (push 2 L G _ HB) as PHB;unfold raise in PHB;rewrite order_rename in PHB;cbn [map] in PHB;rewrite ?successor_rename in PHB.
 pose proof (push 2 L G _ HD) as PHD;unfold raise in PHD;rewrite ArithmeticNormalizedFacts.fact_rename in PHD;cbn [map] in PHD;rewrite ?successor_rename in PHD.
 pose proof (push 2 L G _ HH) as PHH;unfold raise in PHH;unfold ArithmeticNormalizedProgram.query in PHH;rewrite order_rename,ArithmeticCallSyntax.invoke_rename in PHH;cbn [map] in PHH;rewrite ?successor_rename in PHH.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite ArithmeticNormalizedFacts.fact_rename;cbn [map rename_term].
 eapply ArithmeticPrefixVariableConstructors.typed_point;
 [relax PHM|relax PHB|relax PHD|apply here|relax PHH].
Defined.
End ArithmeticPrefixVariableTransport.
Print Assumptions ArithmeticPrefixVariableTransport.advance_point.
Print Assumptions ArithmeticPrefixVariableTransport.typed.
