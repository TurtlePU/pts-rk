(** A fixed receiving table can lift another bank even after its first lift.
    Each recursive call consumes a strict subproof. The same step pays for
    either a new environment cell or an application demand. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticSuccessorDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticEnvironmentLiftBudget ArithmeticPolynomialTermEnvelope ArithmeticRawExponentBudget ArithmeticCallBounds
 ArithmeticPolynomialShiftEnvelope ArithmeticQuoteSlack ArithmeticExponentLaws ArithmeticBinaryConstructors ArithmeticDiscreteOrder.
From ObserverSubstitution Require Import ShiftResources PullResources.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation cell:=(binary GExtend).
Definition scale P:=Tables (raw_bound P) (raw_table P) (pool P) (old_table P) (new_bound P) (new_table P) (pool P).
Definition funded P:=And (ready P) (And (Le (raw_bound P) (pool P)) (Le (ceiling (scale P)) (new_bound P))).
Lemma funded_ren P f:rename_formula f (funded P)=funded (map_terms (rename_term f) P).
Proof. unfold funded;cbn [rename_formula];rewrite ready_ren;reflexivity. Qed.
Definition reserve P j a F q d:=And (Le (Add j d) (pool P)) (And (Le a (pool P)) (And (fits P j F) (fits P j q))).
Lemma reserve_ren P j a F q d f:rename_formula f (reserve P j a F q d)=
 reserve (map_terms (rename_term f) P) (rename_term f j) (rename_term f a) (rename_term f F) (rename_term f q) (rename_term f d).
Proof. reflexivity. Qed.
Lemma reserve_sub P j a F q d f:subst_formula f (reserve P j a F q d)=
 reserve (map_terms (subst_term f) P) (subst_term f j) (subst_term f a) (subst_term f F) (subst_term f q) (subst_term f d).
Proof. reflexivity. Qed.
Lemma begin G P a F q d (A:derives G (Le a (pool P))) (B:derives G (Le F (pool P)))
 (C:derives G (Le q (pool P))) (D:derives G (Le d (pool P))):derives G (reserve P Zero a F q d).
Proof. apply and_intro;[eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|exact D]|].
 apply and_intro;[exact A|apply and_intro;apply seed;assumption]. Qed.
Lemma index_bound G j d B (h:derives G (Le (Add j d) B)):derives G (Le j B).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact h]. Qed.
Lemma proof_bound G j d B (h:derives G (Le (Add j d) B)):derives G (Le d B).
Proof. eapply transitive;[eapply right_equality;[apply ArithmeticAdditionOrder.commutative|apply ArithmeticAdditionCancellation.extend_right]|exact h]. Qed.
Lemma descend G j d e B (h:derives G (Le (Add j d) B)) (c:derives G (Le (Succ e) d)):
 derives G (Le (Add (Succ j) e) B).
Proof. eapply transitive;[|exact h].
 eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticSuccessorDeductions.left_successor|].
 eapply left_equality;[apply arithmetic,addition_successor|].
 apply ArithmeticAdditionOrder.right_monotone,c. Qed.
Lemma weaken G P j x (h:derives G (fits P j x)):derives G (fits P (Succ j) x).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone,successor_right,reflexive|exact h]. Qed.
Lemma down G P j x y (h:derives G (fits P j y)) (l:derives G (Le x y)):derives G (fits P j x).
Proof. eapply ArithmeticRawExponentBudget.code_smaller;[exact l|exact h]. Qed.
Lemma pair_next G P j x y (xfit:derives G (fits P j x)) (yfit:derives G (fits P j y)):
 derives G (fits P (Succ j) (pair_term x y)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[|exact (ArithmeticPairEnvelope.pair_envelope _ _ _ _ xfit yfit)].
 eapply transitive;[|apply ArithmeticEnvironmentLiftBudget.step_budget].
 apply (ArithmeticPolynomialTermEnvelope.depth_monotone 1 3);lia. Qed.
Lemma cell_next G P j F xs (Ffit:derives G (fits P j F)) (xsfit:derives G (fits P j xs)):
 derives G (fits P (Succ j) (cell F xs)).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.step_budget|].
 unfold binary,unary;eapply ArithmeticCallEnvelope.enlarge;[apply (ArithmeticPolynomialTermEnvelope.depth_monotone 2 3);lia|].
 apply ArithmeticPairEnvelope.pair_envelope;[|apply ArithmeticPairEnvelope.pair_envelope;assumption].
 apply ArithmeticQuoteSlack.literal;[cbn;lia|].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,ArithmeticEnvironmentLiftBudget.small|apply ArithmeticAdditionCancellation.extend_right].
Qed.
Lemma pay G P rel fields (M:derives G (funded P)) (n:length fields<=5)
 (money:ArithmeticCallEnvelope.field_envelopes G (exponent (scale P)) fields):derives G (Le (invoke rel fields) (new_bound P)).
Proof. eapply transitive;[|component M]. eapply transitive;[apply ArithmeticCallEnvelope.call_bound;[apply ArithmeticEnvironmentLiftBudget.small|exact money]|].
 apply ArithmeticExponentLaws.monotone,ArithmeticPolynomialTermEnvelope.depth_monotone;lia. Qed.
Lemma field_at G P j x (J:derives G (Le j (pool P))) (h:derives G (fits P j x)):
 derives G (ArithmeticPairEnvelope.envelope (exponent (scale P)) x).
Proof. eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticEnvironmentLiftBudget.monotone;exact J|exact h]. Qed.
Lemma inside G P x (M:derives G (funded P)) (h:derives G (ArithmeticPairEnvelope.envelope (exponent (scale P)) x)):
 derives G (Le x (new_bound P)).
Proof. eapply transitive;[|component M];unfold ceiling;eapply transitive;[|apply ArithmeticExponentLaws.monotone,ArithmeticCallEnvelope.level_increases].
 eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact h]. Qed.
Print Assumptions descend.
Print Assumptions cell_next.
