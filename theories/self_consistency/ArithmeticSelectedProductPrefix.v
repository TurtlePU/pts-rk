(** Carry the two grades of the same declaration through arbitrarily many
    original binders. The newly entered binder supplies its own typing row,
    which also pays for the larger context and prefix. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticDigitBounds ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticNormalizedProgram ArithmeticSelectedProductRoot ArithmeticRankedCopiedPrefix ArithmeticRankedLookupInterfaces
 ArithmeticSelectedDeclarationTransport ArithmeticTypedOffsetPrefix ArithmeticTypingOffsetParameters ArithmeticTypingOffsetCarrier ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetInsertion ArithmeticTypingOffsetSetup ArithmeticRankStampNodes ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticTypedSourceTransfer.
Module ArithmeticSelectedProductPrefix.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda.ArithmeticWorkerBodyLabelledLambda.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state.
Local Abbreviation src:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation family:=ArithmeticSelectedDeclarationTransport.frame.
Local Abbreviation root:=ArithmeticSelectedProductRoot.root.
Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation exd:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Local Abbreviation sort:=(unary TSort).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Theorem advance G F P n D d E U V c cv a i b j A z v t T
 (M:derives G (family F P)) (R:derives G (root F n D U V c cv a i b j)) (L:derives G (pre F n D d E))
 (N:derives G (norm P (Add n d) A)) (S0:derives G (sorted P (Add n d) E A z v))
 (T0:derives G (typing P (Succ (Add n d))(exd E A) t T)):
 derives G (pre F n D (Succ d)(exd E A)).
Proof.
 pose proof (and_left _ _ _ M) as ms;pose proof (and_left _ _ _ (and_right _ _ _ M)) as inc.
 pose proof (and_left _ _ _ (and_right _ _ _ R)) as declared.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ P (src F) ArithmeticNormalizedProgram.Typing _ inc (and_left _ _ _ S0)) as ty.
 pose proof (ArithmeticTypedSourceTransfer.auxiliary _ P (src F) ArithmeticNormalizedProgram.Normal _ inc N) as nf.
 assert (dd:derives G (Le (Succ d)(O.amount F))).
 { eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticDigitBounds.extend_left|].
   eapply transitive;[exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 T0)|do 2 eapply and_right;exact M]. }
 eapply (ArithmeticTypedOffsetPrefix.extension G F n D d E A z v (O.scope_bound F)(O.scope_table F));
 [exact ms|eapply transitive;[exact dd|eapply ArithmeticTypingOffsetModels.amount_input_bound;exact ms]|
 eapply ArithmeticTypingOffsetCarrier.typed_context;[exact ms|eapply and_left;exact declared]|exact L|
 eapply ArithmeticTypingOffsetModels.scope_original;exact ms|eapply ArithmeticTypingOffsetModels.scope_context_bound;exact ms|
 eapply ArithmeticTypingOffsetCarrier.typed_subject;[exact ms|exact ty]|
 eapply (ArithmeticTypingOffsetInsertion.auxiliary_fact _ F ArithmeticNormalizedProgram.Typing);[exact ms|exact ty]|
 eapply (ArithmeticTypingOffsetInsertion.auxiliary_fact _ F ArithmeticNormalizedProgram.Normal);[exact ms|exact nf]|
 eapply (ArithmeticTypingOffsetModels.old_fact _ F Natural);[exact ms|exact (ArithmeticTypedSourceTransfer.numeric _ P (src F) Natural _ inc (and_right _ _ _ S0))]|
 eapply ArithmeticSelectedDeclarationTransport.enough;[exact M|exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 T0)]].
Qed.
Theorem matches G F P n D d E U V c cv a i b j t A B u m v l
 (M:derives G (family F P)) (R:derives G (root F n D U V c cv a i b j)) (L:derives G (pre F n D d E))
 (H:derives G (typing P (Add n d) E (var t)(pi A B))) (I:derives G (number P t d))
 (K:derives G (grades P (Add n d) E A B u m v l)):derives G (And (Eq m i)(Eq l j)).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ M)) as inc.
 eapply (ArithmeticRankedCopiedPrefix.matches G F P n D d E Zero t U V A B a i b j u m v l c).
 - eapply and_left;exact M.
 - eapply and_left;exact inc.
 - eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;[exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 0 H)|do 2 eapply and_right;exact M]].
 - eapply ArithmeticSelectedDeclarationTransport.enough;[exact M|exact (ArithmeticRankStampNodes.visible _ _ _ _ _ _ 1 H)].
 - exact L.
 - eapply and_left;exact R.
 - eapply and_left;eapply and_left;eapply and_right;exact R.
 - eapply and_left;do 2 eapply and_right;exact R.
 - exact H.
 - eapply ArithmeticFactTransport.transport;[|exact I];repeat first [split|exact tt|apply eq_reflexivity|apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero].
 - exact K.
Qed.
End ArithmeticSelectedProductPrefix.
Print Assumptions ArithmeticSelectedProductPrefix.advance.
Print Assumptions ArithmeticSelectedProductPrefix.matches.
