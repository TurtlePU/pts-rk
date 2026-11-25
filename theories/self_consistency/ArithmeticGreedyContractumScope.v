(** Allocate the actual scopes of a raw substitution of a normal argument
    into a normal body, even when its lookup and both normalities were
    accepted by different finite tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticScopeCarrier ArithmeticSubstitutionScope ArithmeticAuxiliaryScope ArithmeticModelCarrier
 ArithmeticOriginalModelExistence ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionRules ArithmeticAdditionCancellation ArithmeticDigitBounds
 ArithmeticTypedSourceParallelEntries ArithmeticParallelPassViewSyntax ArithmeticParallelPassObservation.
Module ArithmeticGreedyContractumScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation bound:=ArithmeticScopeCarrier.scope_limit.
Definition joined P W:=Add W (Add (syntax_bound P) (bound (normal_bound P))).
Definition carrier P W:=bound (joined P W).
Lemma joined_ren P W f:rename_term f (joined P W)=joined (rename_parameters f P) (rename_term f W).
Proof. unfold joined;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Lemma carrier_ren P W f:rename_term f (carrier P W)=carrier (rename_parameters f P) (rename_term f W).
Proof. unfold carrier;rewrite ArithmeticScopeCarrier.scope_limit_rename,joined_ren;reflexivity. Qed.
Definition scope G P W J n t (M:derives G (conditions P)) (MJ:derives G (model (joined P W) J (Succ(joined P W))))
 (F:derives G (normal P n t)):derives G (fact J (Succ(joined P W)) Scope [n;t]).
Proof.
 eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P) (syntax_bound P) (joined P W) (syntax_table P) (normal_table P) J n t).
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
 - exact (original_model _ _ M). - exact MJ. - exact (normal_model _ _ M). - exact F.
 - eapply transitive;[eapply ArithmeticScopeCarrier.field_limit;[exact (ArithmeticTypedSourceParallelEntries.field G P n t 0 F)|exact (ArithmeticTypedSourceParallelEntries.field G P n t 1 F)]|].
   eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition scoped G P W R J U n t x y (M:derives G (conditions P)) (MR:derives G (model W R (Succ W)))
 (MJ:derives G (model (joined P W) J (Succ(joined P W)))) (MU:derives G (model (carrier P W) U (Succ(carrier P W))))
 (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x)) (F:derives G (fact R (Succ W) Substitute [Zero;x;t;y])):
 derives G (fact U (Succ(carrier P W)) Scope [n;y]).
Proof.
 eapply (ArithmeticSubstitutionScope.scope_substitute _ (joined P W) (carrier P W) J U n Zero x t y);[apply reflexive|exact MJ|exact MU|apply zero|
 exact (scope G P W J (Succ n) t M MJ T)|eapply ArithmeticScopeCarrier.lift_fact;[apply reflexive|exact MJ|exact MU|exact (scope G P W J n x M MJ X)]|].
 eapply ArithmeticModelCarrier.original_fact;[apply ArithmeticAdditionCancellation.extend_right|exact MR|exact MJ|exact F].
Qed.
Definition choose G W X (go:forall K f,move G K f->forall R,derives K (model (rename_term f W) R (Succ(rename_term f W)))->derives K (rename_formula f X)):derives G X.
Proof.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G W (Succ W))|];eapply (go _ S _ (Var 0));eapply and_right;apply here.
 Unshelve. intros F H;apply under,renaming;exact H.
Defined.
Theorem supply G P W R n t x y Z (M:derives G (conditions P)) (MR:derives G (model W R (Succ W)))
 (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x)) (F:derives G (fact R (Succ W) Substitute [Zero;x;t;y]))
 (go:forall K f,move G K f->forall U,derives K (model (rename_term f (carrier P W)) U (Succ(rename_term f (carrier P W))))->
 derives K (fact U (Succ(rename_term f (carrier P W))) Scope [rename_term f n;rename_term f y])->derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply (choose G (carrier P W));intros K f m U MU.
 eapply (choose K (rename_term f (joined P W)));intros J g h A MA.
 pose proof (ArithmeticSuperdevelopmentSubstitutionRules.compose _ _ _ _ _ m h) as lift.
 set (r:=fun i=>g (f i)).
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go J r lift (rename_term g U)).
 - pose proof (h _ MU) as mu;rewrite model_rename in mu;cbn [rename_term] in mu;rewrite !rename_term_comp in mu;exact mu.
 - pose proof (h _ MU) as mu;rewrite model_rename in mu;cbn [rename_term] in mu;rewrite !rename_term_comp,!carrier_ren in mu.
   rewrite rename_term_comp,joined_ren in MA. unfold r;rewrite carrier_ren.
   eapply (scoped J (rename_parameters (fun i=>g(f i)) P) (rename_term (fun i=>g(f i)) W) (rename_term (fun i=>g(f i)) R) A (rename_term g U));[| |exact MA|exact mu| | |].
   + pose proof (lift _ M) as h0;rewrite conditions_rename in h0;exact h0.
   + pose proof (lift _ MR) as h0;rewrite model_rename in h0;exact h0.
   + pose proof (lift _ T) as h0;rewrite normal_rename in h0;exact h0.
   + pose proof (lift _ X) as h0;rewrite normal_rename in h0;exact h0.
   + pose proof (lift _ F) as h0;rewrite fact_rename in h0;exact h0.
Qed.
End ArithmeticGreedyContractumScope.
Print Assumptions ArithmeticGreedyContractumScope.supply.
