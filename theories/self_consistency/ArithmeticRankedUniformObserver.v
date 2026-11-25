(** One target rank graph holds all labels with the same hereditary ceiling
    at a fixed original syntax observer and cap, however large the earlier
    observers were. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticFiniteSetActions ArithmeticExponentLaws ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNumericEnvelopes ArithmeticRawExponentBudget ArithmeticRankedLabelCeiling ArithmeticRankedLabelEnvelope ArithmeticRankedCompaction ArithmeticRankedCompactRows ArithmeticRankedRedexProgram ArithmeticSourceModelWitnesses.
Module ArithmeticRankedUniformObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition stamps B W:=Exp (ArithmeticRawExponentBudget.exponent Zero (ArithmeticNumericEnvelopes.ambient B) W).
Definition scalar B W d:=Succ (Add d (Add W (stamps B W))).
Definition size B W d:=ArithmeticRankedCompactRows.cap (scalar B W d).
Lemma size_rename B W d f:rename_term f (size B W d)=size (rename_term f B) (rename_term f W) (rename_term f d).
Proof. unfold size,ArithmeticRankedCompactRows.cap,query;rewrite ArithmeticCallSyntax.invoke_rename;unfold scalar,stamps;cbn [rename_term map];rewrite ArithmeticRawExponentBudget.exponent_rename;reflexivity. Qed.
Definition numbers G B W d t l (T:derives G (Le t W)) (F:derives G (ArithmeticRankedLabelEnvelope.fits B t l)):
 derives G (And (Le W (scalar B W d)) (And (Le (Succ Zero) (scalar B W d)) (And (Le d (scalar B W d)) (Le l (scalar B W d))))).
Proof.
 assert (l0:derives G (Le l (stamps B W))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;[exact F|apply ArithmeticExponentLaws.monotone,ArithmeticRawExponentBudget.monotone;exact T]]).
 repeat apply and_intro;[apply successor_right;eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply successor_right,ArithmeticAdditionCancellation.extend_right|apply successor_right;eapply transitive;[exact l0|eapply transitive;apply ArithmeticDigitBounds.extend_left]].
Defined.
Theorem collect_at G old Z R m C H B W U d top n t l g h T (M:derives G (model old R m Z))
 (E:derives G (fact Z old d n t l g h)) (MC:derives G (ArithmeticRankedLabelCeiling.model C H))
 (L:derives G (ArithmeticRankedLabelCeiling.actual H C B t l)) (MO:derives G (raw W U (Succ W)))
 (S0:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t])) (paid:derives G (Le d top)) (MT:derives G (model (size B W top) U (Succ W) T)):
 derives G (fact T (size B W top) d n t l g h).
Proof.
 pose proof (ArithmeticRankedLabelEnvelope.bound G old Z R m C H B d n t l g h M E MC L) as env.
 pose proof (numbers G B W top t l (ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G U (Succ W) Scope [n;t] 1 S0)) env) as bounds.
 eapply (ArithmeticRankedCompaction.compact _ old Z R m _ _ W U (scalar B W top) _ _ _ _ _ _ M E MT MO S0);[apply reflexive|eapply and_left;exact bounds|eapply and_left;eapply and_right;exact bounds|eapply transitive;[exact paid|eapply and_left;do 2 eapply and_right;exact bounds]|do 3 eapply and_right;exact bounds].
Qed.
Theorem collect G old Z R m C H B W U d n t l g h T (M:derives G (model old R m Z))
 (E:derives G (fact Z old d n t l g h)) (MC:derives G (ArithmeticRankedLabelCeiling.model C H))
 (L:derives G (ArithmeticRankedLabelCeiling.actual H C B t l)) (MO:derives G (raw W U (Succ W)))
 (S0:derives G (ArithmeticCheckerFacts.fact U (Succ W) Scope [n;t])) (MT:derives G (model (size B W d) U (Succ W) T)):
 derives G (fact T (size B W d) d n t l g h).
Proof. exact (collect_at G old Z R m C H B W U d d n t l g h T M E MC L MO S0 (reflexive _ d) MT). Qed.
Theorem allocate G B W U d X (use:forall K f T,ext G K f->derives K (Le T (ArithmeticFiniteSetActions.capacity (Succ (size (rename_term f B) (rename_term f W) (rename_term f d))))) ->derives K (model (size (rename_term f B) (rename_term f W) (rename_term f d)) (rename_term f U) (Succ(rename_term f W)) T)->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (exists_model G (size B W d) U (Succ W))|].
 eapply (use _ S (Var 0) (ArithmeticSourceModelWitnesses.under_binder G _));unfold shift_term;rewrite <-size_rename;first [eapply and_left;apply here|eapply and_right;apply here].
Qed.
End ArithmeticRankedUniformObserver.
Print Assumptions ArithmeticRankedUniformObserver.collect.
Print Assumptions ArithmeticRankedUniformObserver.allocate.
