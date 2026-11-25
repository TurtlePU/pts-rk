(** Rank classifiers are transported directly from their fixed origin.
    The sort is unchanged by the offset, so its numerical rank bound is
    retained; no intermediate classifier typing table becomes a new input. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier
 ArithmeticRelativeModelCarrier ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedEnvironment
 ArithmeticOffsetContextData ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels
 ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetWitnesses ArithmeticTypingOffset.
Module ArithmeticTypingOffsetClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Definition transport G P Q r n D A k E B a av
 (HP:derives G (conditions P))
 (HQ:derives G (ArithmeticHereditaryNormalSetup.conditions Q))
 (CO:derives G (Le (out_bound P) (ArithmeticHereditaryNormalSetup.syntax_bound Q)))
 (CA:derives G (Le (out_aux_bound P) (ArithmeticHereditaryNormalSetup.normal_bound Q)))
 (HK:derives G (Le k n))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
 (HS:derives G (ArithmeticTypingOffsetOrigin.offset P k (amount P) A B))
 (HN:derives G (fact (src_original P) (Succ (src_bound P)) Natural [a;av]))
 (HR:derives G (Le av r))
 (HT:derives G (ArithmeticTypingOffsetOrigin.origin P n D A (unary TSort a))) :
 derives G (ArithmeticTypedEnvironmentSyntax.classified Q r (Add n (amount P)) E B).
Proof.
 pose proof (ArithmeticTypingOffsetWitnesses.classifier G P n D A a av k HP HK HT HN) as HC.
 pose proof (ArithmeticTypingOffset.typing_transport G P n D A (unary TSort a) k E B (unary TSort a)
  HP HT HI HS HC) as HD.
 eapply ArithmeticTypedEnvironment.class_intro.
 - eapply ArithmeticModelCarrier.original_fact;
   [exact CO|exact (target_original G P HP)|exact (ArithmeticHereditaryNormalSetup.original_model G Q HQ)|
    exact (old_fact G P Natural [a;av] HP HN)].
 - exact HR.
 - eapply ArithmeticRelativeModelCarrier.two_model_fact;
   [exact CA|exact CO|exact (target_original G P HP)|exact (ArithmeticHereditaryNormalSetup.original_model G Q HQ)|
    exact (target_auxiliary G P HP)|exact (ArithmeticHereditaryNormalSetup.normal_model G Q HQ)|eapply and_right;exact HD].
Defined.
End ArithmeticTypingOffsetClassifier.
Print Assumptions ArithmeticTypingOffsetClassifier.transport.
