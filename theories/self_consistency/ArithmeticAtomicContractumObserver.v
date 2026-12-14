(** A normal body and a neutral normal argument make the literal original
    substitute normal. Both observations can be made independently of the
    original substitution table. All additional tables are constructed in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticReadbackImageSyntax ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticOriginalModelExistence ArithmeticScopeCarrier ArithmeticAuxiliaryScope ArithmeticWorkerBodyAtomicSyntax ArithmeticWorkerBodyAtomicSubstitution ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticAdditionCancellation ArithmeticDigitBounds.
Module ArithmeticAtomicContractumObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticWorkerBodyAtomicSyntax.ArithmeticWorkerBodyAtomicSyntax.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation scope_cap:=ArithmeticScopeCarrier.scope_limit.
Definition size P B:=Add (syntax_bound P) (Add B (scope_cap (normal_bound P))).
Lemma size_rename P B f:rename_term f (size P B)=size (rename_parameters f P) (rename_term f B).
Proof. unfold size;cbn [rename_term];rewrite ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition capacities G P B:derives G (And (Le (syntax_bound P) (size P B)) (And (Le B (size P B)) (And (Le (scope_cap (normal_bound P)) (size P B)) (Le (normal_bound P) (size P B))))).
Proof. unfold size;apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|]. apply and_intro;[eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]|]. assert (S0:derives G (Le (scope_cap (normal_bound P)) (Add (syntax_bound P) (Add B (scope_cap (normal_bound P)))))) by (eapply transitive;apply ArithmeticDigitBounds.extend_left). apply and_intro;[exact S0|eapply ArithmeticScopeCarrier.carrier_bound;exact S0]. Defined.
Definition transport G mode P Q n t (M:derives G (conditions P)) (N:derives G (conditions Q)) (S0:derives G (Le (syntax_bound P) (syntax_bound Q))) (N0:derives G (Le (normal_bound P) (normal_bound Q))) (H:derives G (seen mode P n t)):derives G (seen mode Q n t).
Proof. eapply (ArithmeticRelativeModelCarrier.two_model_fact G (normal_bound P) (normal_bound Q) (syntax_bound P) (syntax_bound Q) (syntax_table P) (syntax_table Q) (normal_table P) (normal_table Q) (ArithmeticReadbackImageSyntax.normal_op mode) [n;t]);[exact N0|exact S0|exact (original_model _ _ M)|exact (original_model _ _ N)|exact (normal_model _ _ M)|exact (normal_model _ _ N)|exact H]. Defined.
Definition located G P B R E D N T A t n k x y (M:derives G (conditions P)) (Q:derives G (conditions (ArithmeticTypedModelSyntax.instance (size P B) D N T A))) (O:derives G (model B R (Succ B))) (E0:derives G (model (size P B) E (Succ (size P B)))) (U:derives G (sub B R k x t y)) (H:derives G (seen true P (Succ n) t)) (F:derives G (seen false P n x)) (K:derives G (Le k n)):derives G (seen true (ArithmeticTypedModelSyntax.instance (size P B) D N T A) n y).
Proof.
 pose proof (capacities G P B) as C.
 pose proof (and_left _ _ _ C) as SB;pose proof (and_left _ _ _ (and_right _ _ _ C)) as BB;pose proof (and_right _ _ _ (and_right _ _ _ C)) as C0.
 assert (S1:derives G (Le (syntax_bound P) (ArithmeticTypedModelSyntax.syntax_limit (size P B)))) by (eapply transitive;[exact SB|apply ArithmeticTypedModelSyntax.syntax_cover]).
 assert (N1:derives G (Le (normal_bound P) (ArithmeticTypedModelSyntax.normal_limit (size P B)))) by (eapply transitive;[eapply and_right;exact C0|apply ArithmeticTypedModelSyntax.normal_cover]).
 eapply (ArithmeticWorkerBodyAtomicSubstitution.original G true _ (size P B) E t n k x y);[apply and_intro;[exact Q|apply and_intro;[exact E0|apply reflexive]]|exact (ArithmeticModelCarrier.original_fact G B (size P B) R E Substitute [k;x;t;y] BB O E0 U)|eapply transport;[exact M|exact Q|exact S1|exact N1|exact H]|eapply transport;[exact M|exact Q|exact S1|exact N1|exact F]| |exact K].
 eapply (ArithmeticAuxiliaryScope.normal_scope G true (normal_bound P) (syntax_bound P) (size P B) (syntax_table P) (normal_table P) E (Succ n) t);[exact SB|exact (original_model _ _ M)|exact E0|exact (normal_model _ _ M)|exact H|].
 eapply (ArithmeticScopeCarrier.head_bound G (normal_bound P));[eapply and_left;exact C0|apply reflects;exact (field_bound _ _ _ _ [Succ n;t] 0 H)|apply reflects;exact (field_bound _ _ _ _ [Succ n;t] 1 H)].
Defined.
Definition with_raw G B X (use:forall K f E,ext G K f->derives K (model (rename_term f B) E (Succ (rename_term f B)))->derives K (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G B (Succ B))|]. eapply (use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|eapply and_right;apply here]. Defined.
Theorem fresh G P B R t n k x y X (M:derives G (conditions P)) (O:derives G (model B R (Succ B))) (U:derives G (sub B R k x t y)) (H:derives G (seen true P (Succ n) t)) (F:derives G (seen false P n x)) (K:derives G (Le k n))
 (use:forall J f Q,ext G J f->derives J (conditions Q)->derives J (ArithmeticHereditaryNormalSyntax.normal Q (rename_term f n) (rename_term f y))->derives J (rename_formula f X)):derives G X.
Proof.
 apply (with_raw G (size P B));intros J g E m e0.
 apply (ArithmeticSourceModelWitnesses.with_model J (rename_term g (size P B)));intros L h D N T A mh _ _ _ _ q.
 pose (f:=fun i=>h (g i));assert (m0:ext G L f) by (intros Z hz;unfold f;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (mh _ (m _ hz))).
 rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite ArithmeticEquality.rename_term_comp,size_rename in q.
 pose proof (mh _ e0) as e1;rewrite model_rename in e1;cbn [rename_term] in e1;rewrite !ArithmeticEquality.rename_term_comp,!size_rename in e1.
 pose proof (m0 _ M) as mm;rewrite conditions_rename in mm;pose proof (m0 _ O) as oo;rewrite model_rename in oo.
 pose proof (m0 _ U) as uu;unfold sub in uu;rewrite fact_rename in uu;pose proof (m0 _ H) as hh;unfold seen in hh;rewrite fact_rename in hh;pose proof (m0 _ F) as ff;unfold seen in ff;rewrite fact_rename in ff.
 eapply (use L f _ m0 q);eapply (located L (rename_parameters f P) (rename_term f B) (rename_term f R) (rename_term h E) D N T A (rename_term f t) (rename_term f n) (rename_term f k) (rename_term f x) (rename_term f y));[exact mm|exact q|exact oo|exact e1|exact uu|exact hh|exact ff|exact (m0 _ K)].
Qed.
End ArithmeticAtomicContractumObserver.
Print Assumptions ArithmeticAtomicContractumObserver.fresh.
