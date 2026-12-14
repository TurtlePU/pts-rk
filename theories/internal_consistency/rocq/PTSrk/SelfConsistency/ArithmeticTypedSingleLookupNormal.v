(** Keep source typing in its old normal carrier while completing lookups in
    an earlier, larger syntax model. Lookup normality is then constructed in
    the identity model, before any later worker or output model is chosen. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticModelCarrier ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypingContext
 ArithmeticTypingShiftSetup ArithmeticTypingShiftCarrier ArithmeticTypedClassShift
 ArithmeticIdentityReplaceSetup ArithmeticIdentityReplaceSyntax ArithmeticScopeCarrier ArithmeticNormalCallBounds
 ArithmeticNormalLookup.
Module ArithmeticTypedSingleLookupNormal.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Definition context G P S n D t A
 (MP:derives G (conditions P)) (MS:derives G (ArithmeticTypingShiftSetup.conditions S))
 (CB:derives G (Le (syntax_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (CN:derives G (Le (normal_bound P) (ArithmeticTypingShiftSetup.src_bound S)))
 (HT:derives G (typing P n D t A)) :
 derives G (fact (ArithmeticTypingShiftSetup.context_table S) (Succ (ArithmeticTypingShiftSetup.context_bound S)) Context [n;D]).
Proof.
 eapply ArithmeticModelCarrier.original_fact;
 [exact (ArithmeticTypingShiftCarrier.replacement_context_bound G S MS)|
  exact (ArithmeticTypingShiftSetup.replacement_original G S MS)|
  exact (ArithmeticTypingShiftSetup.context_original G S MS)|].
 apply (ArithmeticTypingShiftCarrier.typed_context G S n D t A MS).
 exact (ArithmeticTypedClassShift.source_typing G P S n D t A MP MS CB CN HT).
Defined.
Definition wellformed G P L R N n D t A
 (MP:derives G (conditions P)) (MR:derives G (model L R (Succ L)))
 (MN:derives G (ArithmeticNormalizedFacts.model (normal_bound P) R (Succ L) N (Succ (normal_bound P))))
 (CB:derives G (Le (syntax_bound P) L))
 (HT:derives G (typing P n D t A)) :
 derives G (fact N (Succ (normal_bound P)) (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Wf) [n;D]).
Proof.
 eapply ArithmeticRelativeModelCarrier.two_model_fact;
 [apply reflexive|exact CB|exact (original_model G P MP)|exact MR|exact (normal_model G P MP)|exact MN|].
 exact (ArithmeticTypingContext.typing_context G _ _ _ _ n D t A (normal_model G P MP) HT).
Defined.
Definition construct G P I L R N n D t U i A
 (MP:derives G (conditions P)) (MI:derives G (ArithmeticIdentityReplaceSetup.conditions I))
 (MR:derives G (model L R (Succ L)))
 (MN:derives G (ArithmeticNormalizedFacts.model (normal_bound P) R (Succ L) N (Succ (normal_bound P))))
 (CB:derives G (Le (syntax_bound P) L))
 (CS:derives G (Le (ArithmeticScopeCarrier.scope_limit (Add (normal_bound P) L)) (ArithmeticIdentityReplaceSetup.syntax_bound I)))
 (CN:derives G (Le (ArithmeticNormalCallBounds.both_head (Add (normal_bound P) L) (Add (normal_bound P) L)) (ArithmeticIdentityReplaceSetup.normal_bound I)))
 (HT:derives G (typing P n D t U))
 (HL:derives G (fact R (Succ L) Lookup [D;i;A])) :
 derives G (ArithmeticIdentityReplaceSyntax.normal true I n A).
Proof.
 eapply ArithmeticNormalLookup.lookup_normal;
 [exact CS|exact CN|exact MR|exact (ArithmeticIdentityReplaceSetup.original_model G I MI)|
  exact MN|exact (ArithmeticIdentityReplaceSetup.normal_model G I MI)| |exact HL].
 exact (wellformed G P L R N n D t U MP MR MN CB HT).
Defined.
End ArithmeticTypedSingleLookupNormal.
Print Assumptions ArithmeticTypedSingleLookupNormal.construct.
