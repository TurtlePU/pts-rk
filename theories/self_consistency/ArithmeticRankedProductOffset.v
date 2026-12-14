(** Transport the two formation grades of a product across an arbitrary
    typed insertion. The body uses the lifted cutoff and the shifted domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport ArithmeticTypedEnvironmentSyntax ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda ArithmeticFusedFutureEntry ArithmeticSelectedDeclarationTransport ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetTransport ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetModels ArithmeticTypingOffsetOperations ArithmeticTypingOffset ArithmeticOffsetContextData ArithmeticOffsetSubstitutionSetup.
Module ArithmeticRankedProductOffset.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda
 ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Local Abbreviation source:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation dest:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation Ext:=(binary GExtend).
Local Abbreviation Sort:=(unary TSort).
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Definition insert P n D k E:=ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E.
Definition offset P k t u:=fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u].
Definition sorted G P n D k E t u a i (M:derives G (conditions P)) (I:derives G (insert P n D k E))
 (A:derives G (ArithmeticWorkerBodyLabelledLambda.sorted (source P) n D t a i)) (F:derives G (offset P k t u)):
 derives G (ArithmeticWorkerBodyLabelledLambda.sorted (dest P) (Add n (amount P)) E u a i).
Proof.
 pose proof (and_left _ _ _ A) as ty;pose proof (and_right _ _ _ A) as num.
 assert (field:forall i,derives G (Le (nth i [n;D;t;Sort a] Zero) (ArithmeticOffsetSubstitutionSetup.source_bound (substitutions P)))) by (intro j;eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ (Succ (src_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;t;Sort a] j ty)|exact (source_input_bound _ _ M)]).
 pose proof (ArithmeticTypingOffsetOperations.classifier_offset G P k a i M (transitive _ _ _ _ (ArithmeticTypingOffsetTransport.cutoff _ _ _ _ _ _ M I) (field 0)) (field 3) num) as so.
 apply and_intro;[eapply and_right;exact (ArithmeticTypingOffset.typing_transport G P n D t (Sort a) k E u (Sort a) M ty I F so)|exact (old_fact _ P Natural _ M num)].
Defined.
Theorem components G P n D k E A B U V a i b j (M:derives G (conditions P)) (I:derives G (insert P n D k E))
 (L:derives G (grades (source P) n D A B a i b j)) (X:derives G (offset P k A U)) (Y:derives G (offset P (Succ k) B V)):
 derives G (grades (dest P) (Add n (amount P)) E U V a i b j).
Proof.
 pose proof (and_right _ _ _ L) as cod;pose proof (ArithmeticTypingOffsetCarrier.typed_context _ P (Succ n) (Ext D A) B (Sort b) M (and_left _ _ _ cod)) as ctx.
 pose proof (ArithmeticTypingOffsetTransport.lift_insertion G P n D k E A U M I ctx X) as bind.
 pose proof (sorted _ P (Succ n) (Ext D A) (Succ k) (Ext E U) B V b j M bind cod Y) as moved.
 apply and_intro;[exact (sorted _ P n D k E A U a i M I (and_left _ _ _ L) X)|apply and_intro;[|eapply and_right;exact moved]].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact moved];split;[apply ArithmeticSuccessorDeductions.left_successor|repeat split;first [apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticRankedProductOffset.
Print Assumptions ArithmeticRankedProductOffset.components.
