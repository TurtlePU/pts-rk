(** Recover an actual compact normal argument, its self-readback, and
    substitution for the newest variable in the selected physical prefix. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticOriginalModelExistence ArithmeticNormalizedModelExistence ArithmeticRelativeModelCarrier
 ArithmeticScopeSerialization ArithmeticSerializationBounds ArithmeticWorkerSourceScope
 ArithmeticQuoteEnvelopes ArithmeticQuoteOutputSyntax ArithmeticNormalQuotation ArithmeticSubstitutionConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTermTowerBounds
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticWorkerConstructionSetup
 ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedNumerics ArithmeticFusedGradedFunding
 ArithmeticFusedZeroSelection ArithmeticFusedZeroBinderPrice.
Module ArithmeticFusedTerminalNormalArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact. Local Abbreviation model:=ArithmeticCheckerFacts.model.
Local Abbreviation quote:=ArithmeticQuoteEnvelopes.limit. Local Abbreviation ser:=ArithmeticSerializationBounds.limit.
Local Abbreviation cert:=ArithmeticQuoteOutputSyntax.certificate.
Local Abbreviation v0:=(unary TVar (nc 0)).
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation X:=ArithmeticFusedCapturedNumerics.carrier.
Definition code G J W T n u (mj:derives G (conditions J)) (mt:derives G (model W T (Succ W)))
 (room:derives G (Le (ser (ArithmeticWorkerSourceScope.limit J)) W)) (nf:derives G (norm J n u)):
 derives G (fact T (Succ W) Code [u]).
Proof.
 pose proof (renaming _ _ S mj) as pj;rewrite conditions_rename in pj.
 pose proof (renaming _ _ S mt) as pt;rewrite ArithmeticCheckerFacts.model_rename in pt.
 pose proof (renaming _ _ S nf) as pn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in pn.
 pose proof (renaming _ _ S room) as pc;cbn [rename_formula] in pc;rewrite ArithmeticSerializationBounds.limit_rename in pc.
 pose (b:=ArithmeticWorkerSourceScope.limit J).
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G b (Succ b))|].
 unfold shift_formula;rewrite ArithmeticCheckerFacts.fact_rename.
 match goal with |-derives ?H _=>assert (mm:derives H (model (shift_term b) (Var 0) (Succ (shift_term b)))) by (eapply and_right;apply here) end.
 eapply ArithmeticScopeSerialization.scope_code;[exact mm|relax pt|relax pc|].
 eapply (ArithmeticWorkerSourceScope.from_normal _ (rename_parameters S J));[relax pj|exact mm| | |relax pn].
 all:unfold b,shift_term;rewrite ArithmeticWorkerSourceScope.limit_rename;first [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
Defined.
Definition self_read G J W T A n u (mj:derives G (conditions J)) (mt:derives G (model W T (Succ W)))
 (ma:derives G (ArithmeticNormalizedFacts.model W T (Succ W) A (Succ W)))
 (syntax_room:derives G (Le (syntax_bound J) W)) (room:derives G (Le (quote (normal_bound J)) W))
 (nf:derives G (norm J n u)):derives G (cert true W A n u).
Proof.
 pose proof (renaming _ _ S mj) as pj;rewrite conditions_rename in pj.
 pose proof (renaming _ _ S mt) as pt;rewrite ArithmeticCheckerFacts.model_rename in pt.
 pose proof (renaming _ _ S ma) as pa;rewrite ArithmeticNormalizedFacts.model_rename in pa.
 pose proof (renaming _ _ S nf) as pn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in pn.
 pose proof (renaming _ _ S syntax_room) as ps;cbn [rename_formula] in ps.
 pose proof (renaming _ _ S room) as pc;cbn [rename_formula] in pc;rewrite ArithmeticQuoteEnvelopes.limit_rename in pc.
 eapply ex_elim;[exact (ArithmeticNormalizedModelExistence.exists_model G (normal_bound J) T (Succ W) (Succ (normal_bound J)))|].
 unfold shift_formula;rewrite ArithmeticQuoteOutputSyntax.certificate_rename.
 match goal with |-derives ?H _=>assert (mm:derives H (ArithmeticNormalizedFacts.model (shift_term (normal_bound J)) (shift_term T) (Succ (shift_term W)) (Var 0) (Succ (shift_term (normal_bound J))))) by (eapply and_right;apply here) end.
 eapply ArithmeticNormalQuotation.quote_normal;[exact mm|relax pa|relax pc|].
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal);
 [apply reflexive|relax ps|exact (original_model _ _ (under _ _ _ pj))|relax pt|exact (normal_model _ _ (under _ _ _ pj))|exact mm|relax pn].
Defined.
Definition heads a b:=ArithmeticFusedZeroSelection.sum [a;b;quote b;ser (Add a (invoke Scope [b;b]));invoke Substitute [Zero;b;v0;b]].
Lemma act a b f:subst_term f (heads a b)=heads (subst_term f a) (subst_term f b).
Proof. unfold heads,ArithmeticFusedZeroSelection.sum;cbn [fold_right subst_term];rewrite ArithmeticQuoteEnvelopes.limit_subst,ArithmeticSerializationBounds.limit_subst;cbn [subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma fits:ArithmeticTermTowerBounds.height (heads (Var 0) (Var 1))<=1706.
Proof. vm_compute;lia. Qed.
Definition paid G s a b (ba:derives G (Le a (X s))) (bb:derives G (Le b (X s))):derives G (Le (heads a b) (Q.src_bound (target s))).
Proof. eapply transitive;[|exact (ArithmeticFusedGradedFunding.source_credit G s)].
 eapply transitive;[eapply ArithmeticFusedZeroBinderPrice.two;[exact act|reflexivity|exact ba|exact bb]|apply ArithmeticTermTowerBounds.height_monotone;exact fits]. Defined.
Section Physical.
Context (G:list formula) (s:setup) (n u:term).
Let J:=K s. Let P:=target s. Let b:=Q.src_bound P.
Context (mk:derives G (conditions J)) (m:derives G (ArithmeticTypingOffsetSetup.conditions P)) (nf:derives G (norm J n u)).
Let sb:derives G (Le (syntax_bound J) (X s)):=transitive _ _ _ _ (ArithmeticFusedCapturedNumerics.syntax_base G s) (ArithmeticFusedCapturedNumerics.base_carrier G s).
Let nb:derives G (Le (normal_bound J) (X s)):=transitive _ _ _ _ (ArithmeticFusedCapturedNumerics.normal_base G s) (ArithmeticFusedCapturedNumerics.base_carrier G s).
Let budget:=paid G s _ _ sb nb.
Local Ltac pay:=eapply transitive;[|exact budget];unfold heads;ArithmeticFusedZeroSelection.pick.
Let mo:=ArithmeticTypingOffsetSetup.source_original _ _ m.
Let ma:=ArithmeticTypingOffsetSetup.source_auxiliary _ _ m.
Definition quoted:derives G (cert true b (Q.src_aux P) n u).
Proof. eapply self_read;[exact mk|exact mo|exact ma|pay|pay|exact nf]. Defined.
Definition normal:derives G (ArithmeticNormalizedFacts.fact (Q.src_aux P) (Succ b) ArithmeticNormalizedProgram.Normal [n;u]).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound J) b (syntax_bound J) b);[pay|pay|exact (original_model _ _ mk)|exact mo|exact (normal_model _ _ mk)|exact ma|exact nf]. Defined.
Definition substitution (z:derives G (fact (Q.src_original P) (Succ b) Natural [nc 0;Zero])):
 derives G (fact (Q.src_original P) (Succ b) Substitute [Zero;u;v0;u]).
Proof.
 eapply ArithmeticSubstitutionConstructors.selected;[exact mo|eapply code;[exact mk|exact mo|pay|exact nf]|exact z|].
 assert (bu:derives G (Le u (X s))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;u] 1 nf)|exact nb]).
 eapply transitive;[|exact (paid G s _ _ sb bu)];unfold heads;ArithmeticFusedZeroSelection.pick.
Defined.
End Physical.
End ArithmeticFusedTerminalNormalArgument.
Print Assumptions ArithmeticFusedTerminalNormalArgument.quoted.
Print Assumptions ArithmeticFusedTerminalNormalArgument.substitution.
