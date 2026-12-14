(** Actual counted operations preserve one fixed logarithmic reserve. The
    output is an existing count-graph witness, not just a numerical estimate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticExponentLaws ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticTermNodesProgram ArithmeticBoundedTermNodes ArithmeticSubstitutionNodesSyntax ArithmeticSubstitutionNodes
 ArithmeticNormalizedFacts ArithmeticWeakTargetNodesSyntax ArithmeticWeakTargetNodes
 ArithmeticEnvironmentNodesSetup ArithmeticReplacementNodesSyntax ArithmeticReplacementNodes
 ArithmeticReadbackRawReserve.
Module ArithmeticReadbackCountReserve.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition next a:=Add a a.
Definition result C H a h A u:=And
 (ArithmeticReadbackRawReserve.reserve (Succ Zero) (next a) h A)
 (ArithmeticBoundedTermNodes.entry C H (Exp (next a)) u).
Definition step G a k h A
 (HK:derives G (Le (Succ h) k))
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A)) :
 derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) (next a) h A).
Proof. exact (ArithmeticReadbackRawReserve.count_update G a k h A HK HR). Defined.
Definition product_limit G a k h A i j
 (HK:derives G (Le (Succ h) k))
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (HI:derives G (Le i (Exp a))) (HJ:derives G (Le j (Exp a))) : derives G (Le (Mul i j) (Exp A)).
Proof.
 eapply transitive;[exact (ArithmeticReadbackRawReserve.product_count G i j a HI HJ)|].
 apply ArithmeticExponentLaws.monotone.
 exact (ArithmeticReadbackRawReserve.current G (Succ Zero) (next a) h A (step G a k h A HK HR)).
Defined.
Definition from_count G C H a k h A i j u
 (HK:derives G (Le (Succ h) k))
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (HI:derives G (Le i (Exp a))) (HJ:derives G (Le j (Exp a)))
 (HU:derives G (ArithmeticBoundedTermNodes.entry C H (Mul i j) u)) : derives G (result C H a h A u).
Proof.
 apply and_intro;[exact (step G a k h A HK HR)|].
 eapply ArithmeticBoundedTermNodes.enlarge;
 [exact (ArithmeticReadbackRawReserve.product_count G i j a HI HJ)|exact HU].
Defined.
Definition substitution G W R C H a k h A t v u c i j
 (MR:derives G (model W R (Succ W)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (ArithmeticSubstitutionNodesSyntax.capacity W C (Exp A)))
 (HT:derives G (ArithmeticTermNodesProgram.fact C H t i))
 (HV:derives G (ArithmeticTermNodesProgram.fact C H v j))
 (HF:derives G (fact R (Succ W) Substitute [c;v;t;u]))
 (HK:derives G (Le (Succ h) k))
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (HI:derives G (Le i (Exp a))) (HJ:derives G (Le j (Exp a))) : derives G (result C H a h A u).
Proof.
 eapply from_count;[exact HK|exact HR|exact HI|exact HJ|].
 eapply ArithmeticSubstitutionNodes.bounded;[exact MR|exact MH|exact HQ|exact HT|exact HV|exact HF|].
 exact (product_limit G a k h A i j HK HR HI HJ).
Defined.
Definition weak_step G W R V T C H a k h A t n d u s
 (MR:derives G (model W R (Succ W)))
 (MN:derives G (ArithmeticNormalizedFacts.model V R (Succ W) T (Succ V)))
 (MH:derives G (ArithmeticTermNodesProgram.model C H))
 (HQ:derives G (ArithmeticWeakTargetNodesSyntax.capacity W V C (Exp A)))
 (HT:derives G (ArithmeticTermNodesProgram.fact C H t s))
 (HF:derives G (ArithmeticWeakTargetNodesSyntax.weak V T n t d u))
 (HK:derives G (Le (Succ h) k))
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (HS:derives G (Le s (Exp a))) : derives G (result C H a h A u).
Proof.
 eapply from_count;[exact HK|exact HR|exact HS|exact HS|].
 eapply ArithmeticWeakTargetNodes.bounded;[exact MR|exact MN|exact MH|exact HQ|exact HT|exact HF|].
 exact (product_limit G a k h A s s HK HR HS HS).
Defined.
Definition replacement G P a k h A t n E u s
 (HM:derives G (ArithmeticEnvironmentNodesSetup.conditions P))
 (HQ:derives G (ArithmeticReplacementNodesSyntax.capacity P (Exp A)))
 (HE:derives G (ArithmeticEnvironmentNodesSetup.listed P E))
 (HT:derives G (ArithmeticReplacementNodesSyntax.count P t s))
 (HF:derives G (ArithmeticReplacementNodesSyntax.replacement P n E t u))
 (HK:derives G (Le (Succ h) k))
 (HR:derives G (ArithmeticReadbackRawReserve.reserve (Succ Zero) a k A))
 (HS:derives G (Le s (Exp a)))
 (HB:derives G (Le (ArithmeticEnvironmentNodesSetup.entry_bound P) (Exp a))) :
 derives G (result (ArithmeticEnvironmentNodesSetup.node_bound P) (ArithmeticEnvironmentNodesSetup.node_table P) a h A u).
Proof.
 eapply from_count;[exact HK|exact HR|exact HS|exact HB|].
 eapply ArithmeticReplacementNodes.preserve;[exact HM|exact HQ|exact HE|exact HT|exact HF|].
 exact (product_limit G a k h A s (ArithmeticEnvironmentNodesSetup.entry_bound P) HK HR HS HB).
Defined.
End ArithmeticReadbackCountReserve.
Print Assumptions ArithmeticReadbackCountReserve.substitution.
Print Assumptions ArithmeticReadbackCountReserve.weak_step.
Print Assumptions ArithmeticReadbackCountReserve.replacement.
