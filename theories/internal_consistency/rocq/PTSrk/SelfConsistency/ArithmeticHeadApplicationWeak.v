(** Lift an actual original WeakTarget through application in the constructed
    destination model. Inclusion and every new query/witness bound are derived. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticInductionSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticRelativeModelCarrier ArithmeticPositiveMonotonicity ArithmeticWeakReadbackConstructors
 ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds ArithmeticHeadApplicationSetup ArithmeticHeadApplicationSyntax.
Module ArithmeticHeadApplicationWeak.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHeadApplicationParameters.ArithmeticHeadApplicationParameters ArithmeticHeadApplicationBounds.ArithmeticHeadApplicationBounds
 ArithmeticHeadApplicationSetup.ArithmeticHeadApplicationSetup ArithmeticHeadApplicationSyntax.ArithmeticHeadApplicationSyntax.
Definition weak_field G P n t w u z
 (HF:derives G (fact (source_table P) (Succ (source_bound P)) Context [n;t;w;u])) :
 derives G (Le (nth z [n;t;w;u] Zero) (base P)).
Proof. eapply transitive;[apply reflects;exact (field_bound G (source_table P) (Succ (source_bound P)) Context [n;t;w;u] z HF)|apply normal_cover]. Defined.
Definition export_weak G P n t w u (HM:derives G (conditions P))
 (HF:derives G (fact (source_table P) (Succ (source_bound P)) Context [n;t;w;u])) :
 derives G (fact (target_normal_table P) (Succ (limit P)) Context [n;t;w;u]).
Proof.
 eapply (ArithmeticRelativeModelCarrier.normalized_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.WeakTarget);
 [apply normal_increase|apply reflexive| |exact (normal_model G P HM)|exact (target_normal_model G P HM)|exact HF].
 unfold ArithmeticPositiveMonotonicity.included,before;apply all_intro,imp_intro,imp_intro,imp_intro,here.
Defined.
Definition lift_weak G P n t w u x (HM:derives G (conditions P))
 (HF:derives G (fact (source_table P) (Succ (source_bound P)) Context [n;t;w;u]))
 (HX:derives G (scope P n x)) :
 derives G (fact (target_normal_table P) (Succ (limit P)) Context [n;application t x;witness w;application u x]).
Proof.
 eapply ArithmeticWeakReadbackConstructors.function;
 [exact (target_normal_model G P HM)|exact (export_weak G P n t w u HM HF)|exact HX|].
 apply weak_query_bound;[exact (weak_field G P n t w u 0 HF)|exact (weak_field G P n t w u 1 HF)|
 exact (weak_field G P n t w u 2 HF)|exact (weak_field G P n t w u 3 HF)|exact (scope_field G P n x 1 HX)].
Defined.
Definition witness_cover G P n t w u (HF:derives G (fact (source_table P) (Succ (source_bound P)) Context [n;t;w;u])) :
 derives G (Le (witness w) (limit P)).
Proof. eapply transitive;[apply witness_bound;exact (weak_field G P n t w u 2 HF)|apply fields_cover]. Defined.
Definition target_cover G P n t w u x (HF:derives G (fact (source_table P) (Succ (source_bound P)) Context [n;t;w;u]))
 (HX:derives G (scope P n x)) : derives G (Le (application u x) (limit P)).
Proof. eapply transitive;[apply application_bound;[exact (weak_field G P n t w u 3 HF)|exact (scope_field G P n x 1 HX)]|apply fields_cover]. Defined.
End ArithmeticHeadApplicationWeak.
Print Assumptions ArithmeticHeadApplicationWeak.export_weak.
Print Assumptions ArithmeticHeadApplicationWeak.lift_weak.
