(** Scope the literal raw substitute at a bound fixed before either grade
    decoration is chosen. The body and argument come from the normal checker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourceParallelEntries ArithmeticAuxiliaryScope ArithmeticSubstitutionScope
 ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticAtomicContractumObserver ArithmeticSourceModelWitnesses.
Module ArithmeticTypedContractumScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation rn:=rename_term.
Local Abbreviation lim:=ArithmeticScopeCarrier.scope_limit.
Definition base P W:=Add W (Add (syntax_bound P) (normal_bound P)).
Definition source P W:=lim (base P W).
Definition target P W:=lim (source P W).
Lemma source_ren P W f:rn f (source P W)=source (rename_parameters f P) (rn f W).
Proof. unfold source;rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma target_ren P W f:rn f (target P W)=target (rename_parameters f P) (rn f W).
Proof. unfold target;rewrite ArithmeticScopeCarrier.scope_limit_rename,source_ren;reflexivity. Qed.
Definition input G P W U n t (M:derives G (conditions P)) (T:derives G (model (source P W) U (Succ (source P W))))
 (N:derives G (normal P n t)):derives G (fact U (Succ (source P W)) Scope [n;t]).
Proof.
 assert (v:derives G (Le (syntax_bound P) (base P W))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]).
 assert (w:derives G (Le (normal_bound P) (base P W))) by (eapply transitive;apply ArithmeticDigitBounds.extend_left).
 eapply (ArithmeticAuxiliaryScope.normal_scope _ true (normal_bound P) (syntax_bound P));[eapply transitive;[exact v|apply ArithmeticScopeCarrier.carrier_bound,reflexive]|
 exact (original_model _ _ M)|exact T|exact (normal_model _ _ M)|exact N|].
 apply ArithmeticScopeCarrier.field_limit;[exact (transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field G P n t 0 N) w)|exact (transitive _ _ _ _ (ArithmeticTypedSourceParallelEntries.field G P n t 1 N) w)]. Defined.
Definition in_models G P W R U V n x t y (M:derives G (conditions P)) (MR:derives G (model W R (Succ W)))
 (A:derives G (model (source P W) U (Succ (source P W)))) (B:derives G (model (target P W) V (Succ (target P W))))
 (NX:derives G (normal P n x)) (NT:derives G (normal P (Succ n) t)) (S:derives G (fact R (Succ W) Substitute [Zero;x;t;y])):
 derives G (fact V (Succ (target P W)) Scope [n;y]).
Proof. eapply (ArithmeticSubstitutionScope.scope_substitute _ (source P W) (target P W) U V n Zero x t y);[apply reflexive|exact A|exact B|apply zero|
 exact (input _ P W U (Succ n) t M A NT)|eapply (ArithmeticScopeCarrier.lift_fact _ (source P W));[apply reflexive|exact A|exact B|exact (input _ P W U n x M A NX)]|].
 eapply (ArithmeticModelCarrier.original_fact _ W);[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticScopeCarrier.carrier_bound,reflexive]|exact MR|exact A|exact S].
Defined.
Theorem scoped G P W R V n x t y (M:derives G (conditions P)) (MR:derives G (model W R (Succ W)))
 (B:derives G (model (target P W) V (Succ (target P W)))) (NX:derives G (normal P n x)) (NT:derives G (normal P (Succ n) t))
 (S:derives G (fact R (Succ W) Substitute [Zero;x;t;y])):derives G (fact V (Succ (target P W)) Scope [n;y]).
Proof. eapply (ArithmeticAtomicContractumObserver.with_raw G (source P W));intros J f U m a;rewrite fact_rename;cbn [rename_term List.map];rewrite target_ren.
 rewrite source_ren in a;eapply (in_models _ (rename_parameters f P) (rn f W) (rn f R) U);[pose proof (m _ M) as h;rewrite conditions_rename in h;exact h|
 pose proof (m _ MR) as h;rewrite model_rename in h;exact h|exact a|pose proof (m _ B) as h;rewrite model_rename in h;cbn [rename_term] in h;rewrite target_ren in h;exact h|
 pose proof (m _ NX) as h;rewrite normal_rename in h;exact h|pose proof (m _ NT) as h;rewrite normal_rename in h;exact h|pose proof (m _ S) as h;rewrite fact_rename in h;exact h].
Qed.
End ArithmeticTypedContractumScope.
Print Assumptions ArithmeticTypedContractumScope.scoped.
