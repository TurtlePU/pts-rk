(** Bound the weak-head contraction and the expanded clock for the literal
    beta redex, including the discarded annotation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticNormalHistorySyntax ArithmeticCheckerProgram ArithmeticNormalizedProgram ArithmeticBetaPrefix ArithmeticArgumentPruning
 ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticReadbackScopeBounds ArithmeticFusedZeroBinderPrice ArithmeticPolynomialWorkerScope
 ArithmeticFusedDomainQuotation ArithmeticQuoteEnvelopes ArithmeticGreedyLocalPrice ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticSourceBetaClockBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation redex:=ArithmeticBetaPrefix.redex.
Local Abbreviation marker:=ArithmeticBetaPrefix.marker.
Local Abbreviation filler:=ArithmeticBetaPrefix.filler.
Definition cost n a t x s d u:=Add (query AShape [atom TSort]) (Add (query NShape [filler])
 (Add (query WeakTarget [n;redex a t x;marker;s]) (query ReadN [n;redex a t x;binary CConversion marker d;u]))).
Lemma cost_sub n a t x s d u f:subst_term f (cost n a t x s d u)=cost (subst_term f n)(subst_term f a)(subst_term f t)(subst_term f x)
 (subst_term f s)(subst_term f d)(subst_term f u).
Proof. unfold cost,query;cbn [subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;cbn [map];rewrite ArithmeticBetaPrefix.redex_subst;reflexivity. Qed.
Definition template:=cost (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6).
Definition depth:=height template.
Lemma small:depth<=256. Proof. vm_compute;lia. Qed.
Theorem bound G B n a t x s d u (F:forall i,derives G (Le (nth i [n;a;t;x;s;d;u] Zero) B)):derives G (Le (cost n a t x s d u) (iterate 256 B)).
Proof.
 eapply transitive;[|apply (height_monotone depth 256 small)];pose proof (expression_bound template G _ B F) as h;unfold template in h;rewrite cost_sub in h;exact h.
Qed.
Definition first G n a t x s d u:derives G (Le (query AShape [atom TSort]) (cost n a t x s d u)).
Proof. apply ArithmeticAdditionCancellation.extend_right. Defined.
Definition second G n a t x s d u:derives G (Le (query NShape [filler]) (cost n a t x s d u)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition weak G n a t x s d u:derives G (Le (query WeakTarget [n;redex a t x;marker;s]) (cost n a t x s d u)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition normal G n a t x s d u:derives G (Le (query ReadN [n;redex a t x;binary CConversion marker d;u]) (cost n a t x s d u)).
Proof. eapply transitive;[apply ArithmeticDigitBounds.extend_left|eapply transitive;apply ArithmeticDigitBounds.extend_left]. Defined.
Definition scopes G S N B (X:derives G (Le S B)) (Y:derives G (Le N B)):derives G (Le (ArithmeticReadbackScopeBounds.limit S N) (iterate 56 B)).
Proof. apply (ArithmeticFusedZeroBinderPrice.two _ 56 ArithmeticReadbackScopeBounds.limit_subst ltac:(vm_compute;reflexivity));assumption. Defined.
End ArithmeticSourceBetaClockBounds.
Print Assumptions ArithmeticSourceBetaClockBounds.bound.
