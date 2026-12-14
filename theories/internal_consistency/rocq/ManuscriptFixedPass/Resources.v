(** All widths are elementary terms in the original input width alone. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticRawExponentBudget
 ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticShiftNodesSyntax
 ArithmeticCallSyntax ArithmeticSubstitutionComposition ArithmeticFormulaActions ArithmeticTermNodesProgram ArithmeticTermNodesBounds ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortShift
 ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace Layers.
From ManuscriptPassSize Require PassSpace.
From ManuscriptFixedPass Require Import FixedLayer Measures.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation qn:=ArithmeticTermNodesProgram.query. Local Abbreviation qs:=ArithmeticWorkerBodySortSupport.query.
Definition physical z:=Add z(PassSpace.ceiling z).
Definition small z:=FixedLayer.receiver(physical z).
Definition scratch z:=Workspace.middle(small z).
Definition service z:=Workspace.next(small z).
Definition store z:=Workspace.price(service z).
Definition counts z:=Add(ArithmeticTermNodesBounds.limit z)(qn(store z)(Exp(store z))).
Definition support z:=Add(qs(PassSpace.payload z)(PassSpace.payload z))(qs(PassSpace.payload z)(store z)).
(** Free fields are seed width, degree, original seed model, receiver,
    substitution model, service model, pass model, count model and sort model. *)
Definition frame (e:env):=FixedLayer.carriers(physical(e 0))(e 5)(e 3)(e 4)(e 6).
Definition meter (e:env) j:=nth j [store(e 0);e 6;service(e 0);e 5;counts(e 0);e 7;support(e 0);e 8;PassSpace.payload(e 0)] Zero.
Definition ready(e:env):=let z:=e 0 in
 And(Le(e 1)z)(And(old z(e 2))(And(old(small z)(e 3))(And(old(scratch z)(e 4))
 (And(old(service z)(e 5))(And(table(store z)(service z)(e 5)(e 6))
 (And(ArithmeticTermNodesProgram.model(counts z)(e 7))(ArithmeticWorkerBodySortSupport.model(support z)(e 8)))))))).
Lemma small_sub z f:subst_term f(small z)=small(subst_term f z).
Proof. unfold small,FixedLayer.receiver,physical;rewrite ArithmeticScopePolynomialRecovery.capacity_subst,ArithmeticScopeCarrier.scope_limit_subst.
 unfold PassSpace.ceiling;cbn [subst_term];rewrite ArithmeticRawExponentBudget.exponent_subst;reflexivity. Qed.
Lemma service_sub z f:subst_term f(service z)=service(subst_term f z).
Proof. unfold service;rewrite Workspace.next_sub,small_sub;reflexivity. Qed.
Lemma scratch_sub z f:subst_term f(scratch z)=scratch(subst_term f z).
Proof. unfold scratch,Workspace.middle;cbn [subst_term];rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,small_sub;reflexivity. Qed.
Lemma store_sub z f:subst_term f(store z)=store(subst_term f z).
Proof. unfold store,Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_subst,service_sub;reflexivity. Qed.
Lemma counts_sub z f:subst_term f(counts z)=counts(subst_term f z).
Proof. unfold counts,qn;cbn [subst_term];rewrite ArithmeticTermNodesBounds.limit_subst,ArithmeticCallSyntax.invoke_subst;
 cbn [map subst_term];rewrite store_sub;reflexivity. Qed.
Lemma support_sub z f:subst_term f(support z)=support(subst_term f z).
Proof. unfold support,qs;cbn [subst_term];rewrite !ArithmeticCallSyntax.invoke_subst;
 cbn [map subst_term];rewrite store_sub;reflexivity. Qed.
Lemma table_sub V W R H f:subst_formula f(table V W R H)=
 table(subst_term f V)(subst_term f W)(subst_term f R)(subst_term f H).
Proof. unfold table;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma old_sub z S f:subst_formula f(old z S)=old(subst_term f z)(subst_term f S).
Proof. unfold old;apply ArithmeticHornModelSubstitution.original_model_subst. Qed.
Local Opaque old table small scratch service store counts support ArithmeticWorkerBodySortSupport.model ArithmeticTermNodesProgram.model.
Lemma actual e:subst_formula e(ready Var)=ready e.
Proof. unfold ready;cbn [subst_formula];rewrite !old_sub,table_sub,ArithmeticTermNodesProgram.model_subst,
 ArithmeticWorkerBodySortSupport.model_subst,!small_sub,!scratch_sub,!service_sub,!store_sub,!counts_sub,!support_sub;reflexivity. Qed.
Lemma ready_ren e f:rename_formula f(ready e)=ready(map_env f e).
Proof. rewrite <-actual,ArithmeticFormulaActions.rename_subst_formula;apply actual. Qed.
Lemma small_ren z f:rename_term f(small z)=small(rename_term f z).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,small_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma store_ren z f:rename_term f(store z)=store(rename_term f z).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,store_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Lemma service_ren z f:rename_term f(service z)=service(rename_term f z).
Proof. rewrite <-ArithmeticSubstitutionComposition.term_variables,service_sub,ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Local Transparent small service store scratch counts support old table.
Lemma room G z:derives G(Le z(small z)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply FixedLayer.base]. Qed.
Lemma pass_room G z:derives G(Le(service z)(store z)).
Proof. apply ArithmeticTermTowerBounds.increasing. Qed.
Lemma layer_at G e (F:derives G(ready e)):layer G(frame e).
Proof. exact(FixedLayer.fixed G (physical(e 0))(e 5)(e 3)(e 4)(e 6)
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))))) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ F))) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F)))) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))))))). Qed.
Lemma measures_at G e (F:derives G(ready e)):derives G(models(meter e)).
Proof.
 unfold models,meter;cbn [nth].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F))))))|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F)))))|].
 apply and_intro;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F)))))))|].
 apply and_intro;[exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ F)))))))|].
 apply and_intro;[apply ArithmeticDigitBounds.extend_left|].
 apply and_intro;[eapply transitive;[apply ArithmeticShiftNodesSyntax.query_monotone;[apply pass_room|apply reflexive]|
 apply ArithmeticDigitBounds.extend_left]|].
 apply and_intro;[apply ArithmeticDigitBounds.extend_left|].
 eapply transitive;[apply ArithmeticWorkerBodySortShift.query_monotone;[apply pass_room|apply reflexive]|apply ArithmeticDigitBounds.extend_left].
Qed.
