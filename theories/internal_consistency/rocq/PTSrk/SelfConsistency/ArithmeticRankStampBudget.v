(** A single elementary carrier for all grade decorations of an original
    syntax tree. The two inner pairings of a binder fit one source node. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticOrderDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticNumericEnvelopes ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticRawExponentBudget
 ArithmeticRankedRedexProgram ArithmeticAdditionCancellation.

Module ArithmeticRankStampBudget.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticPairEnvelope.ArithmeticPairEnvelope
 ArithmeticCallEnvelope.ArithmeticCallEnvelope ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram.
Local Abbreviation cost B t := (ArithmeticRawExponentBudget.exponent Zero (ArithmeticNumericEnvelopes.ambient B) t).
Local Abbreviation fits B t x := (envelope (cost B t) x).
Definition carrier B T:=Exp (level 7 (cost B T)).
Definition field G B t x (H:derives G (Le x B)):derives G (fits B t x).
Proof. apply ArithmeticRawExponentBudget.input;eapply ArithmeticRawExponentBudget.code_smaller;
 [exact H|apply ArithmeticNumericEnvelopes.value_envelope]. Defined.
Definition children G B u v l r (L:derives G (fits B u l)) (R:derives G (fits B v r)):
 derives G (envelope (next (cost B (pair_term u v))) (pair_term l r)).
Proof. apply pair_envelope;eapply enlarge;[|exact L| |exact R];
 apply ArithmeticRawExponentBudget.monotone,ArithmeticCallBounds.forget_successor;
 first [apply ArithmeticPairDeductions.left_bound|apply ArithmeticPairDeductions.right_bound]. Defined.
Definition parent G B tag u v x (H:derives G (envelope (level 2 (cost B (pair_term u v))) x)):
 derives G (fits B (binary tag u v) x).
Proof. eapply enlarge;[|exact H]. eapply transitive;[apply ArithmeticRawExponentBudget.binary_step|].
 apply ArithmeticRawExponentBudget.monotone,ArithmeticPairDeductions.right_bound. Defined.
Theorem binder G B tag u v g a l r (HG:derives G (Le g B)) (HA:derives G (Le a B))
 (L:derives G (fits B u l)) (R:derives G (fits B v r)):derives G (fits B (binary tag u v) (binder_stamp g a l r)).
Proof. apply parent,pair_envelope;[apply pair_envelope;apply field;assumption|apply children;assumption]. Qed.
Theorem application G B u v g l r (HG:derives G (Le g B))
 (L:derives G (fits B u l)) (R:derives G (fits B v r)):derives G (fits B (binary TApp u v) (app_stamp g l r)).
Proof. apply parent,pair_envelope;[eapply enlarge;[apply next_increases|apply field;exact HG]|apply children;assumption]. Qed.
Theorem query_bound G B T d n t l g h (D:derives G (Le d B)) (N:derives G (Le n B))
 (U:derives G (Le t B)) (S:derives G (Le t T)) (L:derives G (fits B t l))
 (V:derives G (Le g B)) (H:derives G (Le h B)):derives G (Le (query d n t l g h) (carrier B T)).
Proof. apply call_bound;[apply ArithmeticRawExponentBudget.small|].
 repeat split;first [apply field;assumption|eapply enlarge;[apply ArithmeticRawExponentBudget.monotone;exact S|exact L]|exact tt]. Qed.
End ArithmeticRankStampBudget.
Print Assumptions ArithmeticRankStampBudget.binder.
Print Assumptions ArithmeticRankStampBudget.application.
Print Assumptions ArithmeticRankStampBudget.query_bound.
