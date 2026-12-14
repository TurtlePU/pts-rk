(** Zero counted head paths are literal identities. Normal subjects admit
    only the identity path. Both statements concern arbitrary accepted codes. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticReadbackImageSyntax ArithmeticNormalWeakExclusion ArithmeticHeadPathProgram.
Module ArithmeticHeadPathZero.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHeadPathProgram.ArithmeticHeadPathProgram.
Definition identity_branch G V T m H n t j u :
 branch identity_rule G V T m H (Succ V) (query n t j u) (And (Eq j Zero) (Eq t u)).
Proof.
 unfold branch,raise;cbn [rename_formula rename_term].
 match goal with |-derives ?C _=>
 pose proof (argument C identity_rule T m H (Succ V) Context [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 1 eq_refl (here _ _)) as HT;
 pose proof (argument C identity_rule T m H (Succ V) Context [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 2 eq_refl (here _ _)) as HJ;
 pose proof (argument C identity_rule T m H (Succ V) Context [Var 0;Var 1;Zero;Var 1] [n;t;j;u] 3 eq_refl (here _ _)) as HU
 end.
 apply and_intro;[apply symmetry;exact HJ|eapply transitivity;[apply symmetry;exact HT|exact HU]].
Defined.
Definition zero_step G V T m H n t u B :
 branch step_rule G V T m H (Succ V) (query n t Zero u) B.
Proof.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>
 pose proof (argument C step_rule T m H (Succ V) Context [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;Zero;u] 2 eq_refl (here _ _)) as HJ
 end.
 eapply imp_elim;[apply arithmetic,successor_nonzero|exact HJ].
Defined.
Definition identity G V T m H n t u (HM:derives G (model V T m H))
 (HF:derives G (fact V H n t Zero u)) : derives G (Eq t u).
Proof.
 eapply cases;[|exact HM|exact HF].
 split;[unfold branch;eapply and_right;exact (identity_branch G V T m H n t Zero u)|].
 split;[apply zero_step|exact tt].
Defined.
Definition normal_step G V H N T R m normal n t j u B
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) (ArithmeticReadbackImageSyntax.normal_op normal) [n;t])) :
 branch step_rule G V T (Succ N) H (Succ V) (query n t j u) B.
Proof.
 pose proof (push 6 V G _ MT) as PM;unfold raise in PM;rewrite ArithmeticNormalizedFacts.model_rename in PM.
 pose proof (push 6 V G _ HN) as PN;unfold raise in PN;rewrite ArithmeticNormalizedFacts.fact_rename in PN;cbn [map rename_term] in PN.
 unfold branch;apply false_elim.
 match goal with |-derives ?C _=>
 pose proof (argument C step_rule T (Succ N) H (Succ V) Context [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 0 eq_refl (here _ _)) as Hscope;
 pose proof (argument C step_rule T (Succ N) H (Succ V) Context [Var 0;Var 1;Succ (Var 2);Var 3] [n;t;j;u] 1 eq_refl (here _ _)) as HI;
 pose proof (external_premise C step_rule T (Succ N) H (Succ V) (query n t j u) 0
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget) [Var 0;Var 1;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as HW
 end.
 eapply ArithmeticNormalWeakExclusion.normal_no_weak;[apply under;exact PM|apply under;exact PN|].
 eapply transport;[|exact HW].
 split;[exact Hscope|split;[exact HI|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition normal_identity G V H N T R m normal n t j u
 (MT:derives G (ArithmeticNormalizedFacts.model N R m T (Succ N)))
 (MH:derives G (model V T (Succ N) H))
 (HN:derives G (ArithmeticNormalizedFacts.fact T (Succ N) (ArithmeticReadbackImageSyntax.normal_op normal) [n;t]))
 (HF:derives G (fact V H n t j u)) : derives G (And (Eq j Zero) (Eq t u)).
Proof.
 eapply cases;[|exact MH|exact HF].
 split;[apply identity_branch|split;[exact (normal_step G V H N T R m normal n t j u _ MT HN)|exact tt]].
Defined.
End ArithmeticHeadPathZero.
Print Assumptions ArithmeticHeadPathZero.identity.
Print Assumptions ArithmeticHeadPathZero.normal_identity.
