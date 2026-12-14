(** Complete prefix-variable transport and model enlargement preserve
    the actual lookup witnesses and their independent field envelope. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticCallBounds
 ArithmeticStructuralCallBounds ArithmeticCallSyntax ArithmeticModelCarrier ArithmeticTypedEnvironmentSyntax ArithmeticTypedShiftLambda ArithmeticTypedLiftFresh
 ArithmeticPrefixVariableSyntax ArithmeticPrefixVariableConstructors ArithmeticPrefixVariableTransport.
Module ArithmeticPrefixVariableOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticArgumentPruning.ArithmeticArgumentPruning
 ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticCallBounds.ArithmeticCallBounds ArithmeticPrefixVariableSyntax.ArithmeticPrefixVariableSyntax.
Import ArithmeticPrefixVariableTransport.ArithmeticPrefixVariableTransport.
Definition point_transfer G B R C S n D u A a i
 (MR:derives G (model B R (Succ B))) (MS:derives G (model C S (Succ C)))
 (HC:derives G (Le B C)) (HP:derives G (point B R n D u A a i)) :
 derives G (point C S n D u A a i).
Proof.
 apply and_intro;[eapply and_left;exact HP|apply and_intro].
 - exact (ArithmeticModelCarrier.original_fact G B C R S Natural [a;i] HC MR MS (and_left _ _ _ (and_right _ _ _ HP))).
 - apply and_intro;[eapply and_left;do 2 eapply and_right;exact HP|].
   exact (ArithmeticModelCarrier.original_fact G B C R S Lookup [D;i;A] HC MR MS (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ HP)))).
Defined.
Definition transfer G B R C S L n D u A
 (MR:derives G (model B R (Succ B))) (MS:derives G (model C S (Succ C)))
 (HC:derives G (Le B C)) (HE:derives G (entry B R L n D u A)) :
 derives G (entry C S L n D u A).
Proof.
 pose proof (push 2 L G _ MR) as PMR;unfold raise in PMR;rewrite model_rename in PMR;rewrite ?successor_rename in PMR.
 pose proof (push 2 L G _ MS) as PMS;unfold raise in PMS;rewrite model_rename in PMS;rewrite ?successor_rename in PMS.
 pose proof (push 2 L G _ HC) as PHC;unfold raise in PHC;rewrite order_rename in PHC;rewrite ?successor_rename in PHC.
 unfold entry in *;eapply ArithmeticBoundedBlockMapping.map_block;[|exact HE].
 eapply point_transfer;[relax PMR|relax PMS|relax PHC|apply here].
Defined.
Definition advance G B R L Lnew n D u A E v V
 (HM:derives G (model B R (Succ B)))
 (HP:derives G (entry B R L n D u A))
 (HE:derives G (fact R (Succ B) Code [E]))
 (HS:derives G (fact R (Succ B) Shift [Zero;A;V]))
 (HV:derives G (fact R (Succ B) Shift [Zero;u;v]))
 (HL:derives G (Le (invoke Lookup [binary GExtend D E;n;V]) B))
 (BV:derives G (Le v Lnew)) (BN:derives G (Le (Succ n) Lnew)) :
 derives G (entry B R Lnew (Succ n) (binary GExtend D E) v V).
Proof.
 pose proof (push 2 L G _ HM) as PHM;unfold raise in PHM;rewrite model_rename in PHM;cbn [map] in PHM;rewrite ?binary_rename,?successor_rename in PHM.
 pose proof (push 2 L G _ HE) as PHE;unfold raise in PHE;rewrite fact_rename in PHE;cbn [map] in PHE;rewrite ?binary_rename,?successor_rename in PHE.
 pose proof (push 2 L G _ HS) as PHS;unfold raise in PHS;rewrite fact_rename in PHS;cbn [map] in PHS;rewrite ?binary_rename,?successor_rename in PHS.
 pose proof (push 2 L G _ HV) as PHV;unfold raise in PHV;rewrite fact_rename in PHV;cbn [map] in PHV;rewrite ?binary_rename,?successor_rename in PHV.
 pose proof (push 2 L G _ HL) as PHL;unfold raise in PHL;rewrite order_rename,ArithmeticCallSyntax.invoke_rename in PHL;cbn [map] in PHL;rewrite ?binary_rename,?successor_rename in PHL.
 pose proof (push 2 L G _ BV) as PBV;unfold raise in PBV;rewrite order_rename in PBV;cbn [map] in PBV;rewrite ?binary_rename,?successor_rename in PBV.
 pose proof (push 2 L G _ BN) as PBN;unfold raise in PBN;rewrite order_rename in PBN;cbn [map] in PBN;rewrite ?binary_rename,?successor_rename in PBN.
 eapply eliminate;[|exact HP].
 unfold raise;rewrite entry_rename,binary_rename;cbn [rename_term].
 eapply advance_point;[relax PHM|apply here|relax PHE|relax PHS|relax PHV| |relax PBV|relax PBN].
 eapply transitive;[|relax PHL].
 apply pair_monotone;[apply reflexive|apply pair_monotone;[apply reflexive|apply pair_monotone;[|apply reflexive]]].
 eapply and_left;do 2 eapply and_right;apply here.
Defined.
Lemma not_rename f A : rename_formula f (Not A)=Not (rename_formula f A). Proof. reflexivity. Qed.
Definition point_not_lambda G B R n D u A a i (HP:derives G (point B R n D u A a i)) :
 derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda u)).
Proof.
 apply imp_intro;eapply imp_elim;[apply ArithmeticTypedLiftFresh.variable_not_lambda|].
 eapply ArithmeticTypedShiftLambda.shape_equal;[apply under;eapply and_left;exact HP|apply here].
Defined.
Definition not_lambda G B R L n D u A (HE:derives G (entry B R L n D u A)) :
 derives G (Not (ArithmeticTypedEnvironmentSyntax.lambda u)).
Proof.
 eapply eliminate;[|exact HE].
 unfold raise;rewrite not_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename.
 eapply point_not_lambda;apply here.
Defined.
End ArithmeticPrefixVariableOperations.
Print Assumptions ArithmeticPrefixVariableOperations.transfer.
Print Assumptions ArithmeticPrefixVariableOperations.advance.
Print Assumptions ArithmeticPrefixVariableOperations.not_lambda.
