(** Simultaneous bounded EA induction for an arbitrary original substitution and an actual body observation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticInductionSyntax
 ArithmeticStrongInduction ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks.
From ObserverSubstitution Require Import ShiftResources.
From ObserverSubstitution Require Import ForwardBank CutInduction.
From ObserverForwardCost Require Import Bank Induction.
From ObserverForwardCost Require TreeCosts ChildrenCosts.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma layers G P tag d (M:derives G (ready P)) (I:derives G (prior P d)):derives G (layer P tag d).
Proof.
 unfold layer;apply ArithmeticBoundedQuantifierBlocks.introduce.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 (new_bound P) _ _ M) as m;unfold ArithmeticQuantifierBlocks.raise in m;rewrite ready_ren in m.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 8 (new_bound P) _ _ I) as i;unfold ArithmeticQuantifierBlocks.raise in i;rewrite prior_ren in i.
 unfold task;do 3 apply imp_intro;destruct tag;[eapply TreeCosts.step|eapply ChildrenCosts.step];
 first [do 3 apply under;assumption|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem all_witnesses G P (M:derives G (ready P)):derives G (All (property P)).
Proof. apply ArithmeticStrongInduction.course_of_values;[apply property_bounded|].
 pose proof (renaming _ _ S M) as m;rewrite ready_ren in m.
 apply all_intro,imp_intro,and_intro;apply layers;[apply under;exact m| |apply under;exact m|].
 all:match goal with |-derives ?J _=>change (derives J (ArithmeticInductionSyntax.before (property (mapped (rename_term S) P)) (Var 0))) end;
 rewrite <-(property_ren P S);apply here.
Qed.
Theorem substitute G P tag k a E F u b y q d (M:derives G (ready P))
 (O:derives G (old P (op tag) [a;E;b;q;d])) (C:derives G (rawf P Substitute [k;u;b;y]))
 (A:derives G (aligned P k a E F u)):
 derives G (rebuilt P tag a F y q d).
Proof. pose proof (all_elim _ _ d (all_witnesses G P M)) as all;rewrite instance in all;destruct tag;eapply run_layer;
 first [exact (and_left _ _ _ M)|exact (and_left _ _ _ all)|exact (and_right _ _ _ all)|exact O|exact C|exact A].
Qed.
Print Assumptions all_witnesses.
Print Assumptions substitute.
