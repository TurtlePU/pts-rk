(** Weak head steps and both forms of normalized readback reduce from their source to their certified output in the contextual graph. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticReadbackScopeSyntax ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticCheckerFacts ArithmeticCallBounds ArithmeticWorkerBodyParallelProgram ArithmeticContextualBeta
 ArithmeticContextualBetaRules ArithmeticReadbackBetaSyntax ArithmeticReadbackBetaBranches ArithmeticTermTowerBounds.
Module ArithmeticReadbackBetaReduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax ArithmeticReadbackBetaSyntax.ArithmeticReadbackBetaSyntax.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation star:=ArithmeticContextualBeta.model.
Local Abbreviation budget:=ArithmeticContextualBetaRules.budget.
Definition step G q V W R m T N d Z n t c u (M:derives G (star W R m N d Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (I:derives G (before (property V W T Z) c))
 (F:derives G (fact T (Succ V) (slot (operation q)) [n;t;c;u])):derives G (reach W Z n t u).
Proof.
 destruct q;eapply ArithmeticNormalizedFacts.cases;[|exact K|exact F| |exact K|exact F| |exact K|exact F].
 - split;[eapply ArithmeticReadbackBetaBranches.beta;eassumption|split;[eapply ArithmeticReadbackBetaBranches.weak_function;eassumption|exact tt]].
 - split;[eapply ArithmeticReadbackBetaBranches.atomic;eassumption|split;[eapply ArithmeticReadbackBetaBranches.abstraction;eassumption|split;[eapply ArithmeticReadbackBetaBranches.expand;eassumption|exact tt]]].
 - split;[eapply ArithmeticReadbackBetaBranches.sort;eassumption|split;[eapply ArithmeticReadbackBetaBranches.variable;eassumption|split;[eapply ArithmeticReadbackBetaBranches.product;eassumption|split;[eapply ArithmeticReadbackBetaBranches.applied;eassumption|exact tt]]]].
Defined.
Definition at_certificate G q V W R m T N d Z c (M:derives G (star W R m N d Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (I:derives G (before (property V W T Z) c)):derives G (one q V W T Z c).
Proof.
 pose proof (push 3 V G _ M) as MP;unfold raise in MP;rewrite ArithmeticContextualBeta.model_rename in MP.
 pose proof (push 3 V G _ L) as LP;unfold raise,budget in LP;cbn [rename_formula] in LP;rewrite ArithmeticTermTowerBounds.iterate_rename in LP.
 pose proof (push 3 V G _ K) as KP;unfold raise in KP;rewrite ArithmeticNormalizedFacts.model_rename in KP.
 pose proof (push 3 V G _ I) as IP;unfold raise in IP;rewrite before_rename,property_rename in IP.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply step;[apply under;exact MP|apply under;exact LP|apply under;exact KP|apply under;exact IP|apply here]. Defined.
Definition all G V W R m T N d Z (M:derives G (star W R m N d Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))):derives G (All (property V W T Z)).
Proof.
 apply course_of_values;[apply joint_bounded|].
 pose proof (renaming _ _ Datatypes.S M) as M1;rewrite ArithmeticContextualBeta.model_rename in M1.
 pose proof (renaming _ _ Datatypes.S L) as L1;unfold budget in L1;cbn [rename_formula] in L1;rewrite ArithmeticTermTowerBounds.iterate_rename in L1.
 pose proof (renaming _ _ Datatypes.S K) as K1;rewrite ArithmeticNormalizedFacts.model_rename in K1.
 apply all_intro,imp_intro.
 match goal with |-derives ?J _=>assert (A:derives J (before (property (shift_term V) (shift_term W) (shift_term T) (shift_term Z)) (Var 0))) by
 (pose proof (here (map shift_formula G) (past (property V W T Z))) as H;assert (E:past (property V W T Z)=before (property (shift_term V) (shift_term W) (shift_term T) (shift_term Z)) (Var 0)) by (unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity);exact (eq_rect _ (fun B=>derives J B) H _ E)) end.
 apply and_intro;[|apply and_intro];(eapply at_certificate;[apply under;exact M1|apply under;exact L1|apply under;exact K1|exact A]).
Defined.
Theorem read G q V W R m T N d Z n t c u (M:derives G (star W R m N d Z)) (L:derives G (Le (budget V) W))
 (K:derives G (ArithmeticNormalizedFacts.model V R m T (Succ V))) (F:derives G (fact T (Succ V) (slot (operation q)) [n;t;c;u])):derives G (reach W Z n t u).
Proof. pose proof (all_elim _ _ c (all G V W R m T N d Z M L K)) as A;rewrite property_inst in A;exact (use _ q _ _ _ _ _ _ _ _ (choose _ q _ _ _ _ _ A) F). Qed.
End ArithmeticReadbackBetaReduction.
Print Assumptions ArithmeticReadbackBetaReduction.read.
