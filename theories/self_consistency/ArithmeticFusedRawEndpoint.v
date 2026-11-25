(** Construct an actual hereditary replacement from raw replacement totality,
    identification of its result in a comparison table, and an independently
    observed normal endpoint. No replacement call at the target is assumed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroReplaySyntax ArithmeticFusedZeroReplay
 ArithmeticRawReplacementProgram ArithmeticRawReplacementCarrier ArithmeticRawNormalRecovery ArithmeticFusedZeroReentry ArithmeticRawNormalRecoverySyntax
 ArithmeticUniformRawReplacement ArithmeticUniformRawTransfer ArithmeticJointApplicationBounds ArithmeticStructuralCallBounds ArithmeticFactTransport
 ArithmeticFusedZeroFrameWitnesses ArithmeticClauseFormula.
Module ArithmeticFusedRawEndpoint.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation size:=ArithmeticFusedZeroReentry.size.
Local Abbreviation reserve:=ArithmeticFusedZeroReentry.reserve.
Local Abbreviation raw:=ArithmeticFusedZeroReplaySyntax.raw.
Local Abbreviation raw_model:=ArithmeticFusedZeroReplaySyntax.raw_model.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation work:=ArithmeticUniformRawReplacement.inputs.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition model G P B A (run:forall J g,move G J g->forall T,derives J (raw_model (rename_parameters g P) (rename_term g B) T)->derives J (rename_formula g A)):
 derives G A.
Proof. eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G B (syntax_table P) (Succ (syntax_bound P)) (Succ B))|].
 eapply (run _ Datatypes.S (fun X HX=>under _ _ _ (renaming _ _ Datatypes.S HX)) (Var 0));eapply and_right;apply here. Defined.
Definition recognizes S U n E t v:=BAll (worker_bound S) (Imp (raw (shift_term (worker_bound S)) (shift_term U) (shift_term n) (shift_term E) (shift_term t) (Var 0))
 (Eq (Var 0) (shift_term v))).
Lemma recognizes_ren S U n E t v f:rename_formula f (recognizes S U n E t v)=recognizes (rename_parameters f S) (rename_term f U)
 (rename_term f n) (rename_term f E) (rename_term f t) (rename_term f v).
Proof. unfold recognizes,BAll,raw;cbn [rename_formula rename_term];rewrite ArithmeticRawReplacementProgram.fact_rename;cbn [map rename_term lift_rename];rewrite !rename_shift;reflexivity. Qed.
Definition identify G S U n E t v x (M:derives G (recognizes S U n E t v)) (F:derives G (raw (worker_bound S) U n E t x)):derives G (Eq x v).
Proof.
 pose proof (all_elim G _ x M) as H;unfold inst,raw in H;cbn [subst_formula subst_term replace_zero] in H;rewrite ArithmeticRawReplacementProgram.fact_subst in H;
 cbn [subst_term replace_zero map] in H;rewrite !instantiate_shift_term in H.
 eapply imp_elim;[eapply imp_elim;[exact H|apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;E;t;x] 3 F)]|exact F].
Defined.
Definition data S K A n k E t v:=And (conditions S) (And (conditions K)
 (And (work (syntax_bound S) (syntax_table S) (worker_bound S) (worker_table S) A n k E t) (And (normal S n v) (And (reserve K A)
 (And (Le (syntax_bound K) (syntax_bound S)) (Le (worker_bound K) (worker_bound S))))))).
Definition result K A n E t v:=And (Le v (size A)) (And (normal K n v) (replaced K Zero n E t v)).
Lemma data_ren S K A n k E t v g:rename_formula g (data S K A n k E t v)=data (rename_parameters g S) (rename_parameters g K)
 (rename_term g A) (rename_term g n) (rename_term g k) (rename_term g E) (rename_term g t) (rename_term g v).
Proof. unfold data;cbn [rename_formula];rewrite !conditions_rename,ArithmeticUniformRawReplacement.inputs_rename,ArithmeticHereditaryNormalSyntax.normal_rename,
 ArithmeticFusedZeroReentry.reserve_rename;reflexivity. Qed.
Lemma result_ren K A n E t v g:rename_formula g (result K A n E t v)=result (rename_parameters g K) (rename_term g A) (rename_term g n)
 (rename_term g E) (rename_term g t) (rename_term g v).
Proof. unfold result;cbn [rename_formula];rewrite ArithmeticFusedZeroReentry.size_rename,ArithmeticHereditaryNormalSyntax.normal_rename,replaced_rename;reflexivity. Qed.
Definition output G S K A n k E t v U T x (M:derives G (data S K A n k E t v)) (MU:derives G (raw_model S (worker_bound S) U))
 (MT:derives G (raw_model K (size A) T)) (I:derives G (recognizes S U n E t v)) (B:derives G (Le x (size A)))
 (F:derives G (raw (size A) T n E t x)) (SC:derives G (ArithmeticCheckerFacts.fact (syntax_table K) (Succ (syntax_bound K)) Scope [n;x])):
 derives G (result K A n E t v).
Proof.
 assert (MS:derives G (conditions S)) by (get M). assert (MK:derives G (conditions K)) by (get M). assert (C:derives G (reserve K A)) by (get M).
 assert (D:derives G (work (syntax_bound S) (syntax_table S) (worker_bound S) (worker_table S) A n k E t)) by (get M).
 assert (EQ:derives G (Eq x v)).
 { eapply identify;[exact I|]. eapply ArithmeticRawReplacementCarrier.two_model_fact;
 [eapply transitive;[apply ArithmeticJointApplicationBounds.node_cover|eapply transitive;[apply ArithmeticJointApplicationBounds.output_cover|
 eapply transitive;[eapply and_left;eapply and_right;exact C|get M]]]|get M|exact (original_model _ _ MK)|exact (original_model _ _ MS)|exact MT|exact MU|exact F]. }
 assert (NV:derives G (normal S n v)) by (get M).
 assert (NX:derives G (normal K n x)).
 { eapply (ArithmeticRawNormalRecovery.recover _ true);[exact (normal_model _ _ MS)|exact (original_model _ _ MK)|exact (normal_model _ _ MK)|do 2 eapply and_right;exact C| |exact SC|].
   - eapply ArithmeticFactTransport.transport;[|exact NV];
     split;[apply eq_reflexivity|split;[apply symmetry;exact EQ|exact tt]].
   - assert (bn:derives G (Le n A)) by (get D). unfold ArithmeticFusedZeroReentry.scope_limit,invoke;
     repeat first [assumption|apply reflexive|apply ArithmeticStructuralCallBounds.pair_monotone]. }
 apply and_intro;[eapply left_equality;[exact EQ|exact B]|apply and_intro].
 - eapply ArithmeticFactTransport.transport;[|exact NX];split;[apply eq_reflexivity|split;[exact EQ|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticFusedZeroReplay.replay _ K (size A) T t n E x);[exact MK|exact MT|get C|exact F|exact NX]].
   do 4 (split;[apply eq_reflexivity|]);split;[exact EQ|exact tt].
Defined.
Definition realize G S K A n k E t v U (M:derives G (data S K A n k E t v)) (MU:derives G (raw_model S (worker_bound S) U))
 (I:derives G (recognizes S U n E t v)):derives G (result K A n E t v).
Proof.
 apply (model G K (size A));intros J g mv T MT. rewrite result_ren.
 pose (S':=rename_parameters g S);pose (K':=rename_parameters g K). pose (A':=rename_term g A).
 pose proof (mv _ M) as PM;rewrite data_ren in PM. pose proof (mv _ I) as PI;rewrite recognizes_ren in PI.
 pose proof (mv _ MU) as PU;unfold raw_model in PU;rewrite ArithmeticRawReplacementProgram.model_rename in PU.
 rewrite ArithmeticFusedZeroReentry.size_rename in MT.
 assert (MK:derives J (conditions K')) by (get PM). assert (C:derives J (reserve K' A')) by (get PM).
 pose proof (ArithmeticUniformRawTransfer.total J _ _ _ _ A' (syntax_bound K') (syntax_table K') (size A') T (rename_term g n) (rename_term g k)
 (rename_term g E) (rename_term g t) ltac:(get PM) (original_model _ _ MK) MT ltac:(get C) (reflexive _ _)) as cert.
 pose proof (renaming _ _ Datatypes.S PM) as pM;rewrite data_ren in pM. pose proof (renaming _ _ Datatypes.S PI) as pI;rewrite recognizes_ren in pI.
 pose proof (renaming _ _ Datatypes.S MT) as pT;unfold raw_model in pT;rewrite ArithmeticRawReplacementProgram.model_rename in pT;cbn [rename_term] in pT;rewrite !ArithmeticFusedZeroReentry.size_rename in pT.
 pose proof (renaming _ _ Datatypes.S PU) as pU;rewrite ArithmeticRawReplacementProgram.model_rename in pU.
 eapply ex_elim;[exact cert|]. unfold shift_formula;rewrite result_ren.
 eapply (output _ (rename_parameters Datatypes.S S') (rename_parameters Datatypes.S K') (shift_term A') _ (shift_term (rename_term g k)) _ _ _ (shift_term (rename_term g U)) (shift_term T) (Var 0));
 [apply under;exact pM|apply under;exact pU|apply under;exact pT|apply under;exact pI|unfold shift_term;rewrite <-ArithmeticFusedZeroReentry.size_rename;eapply and_left;apply here|
 unfold shift_term;rewrite <-ArithmeticFusedZeroReentry.size_rename;eapply and_left;eapply and_right;apply here|do 2 eapply and_right;apply here].
Defined.
End ArithmeticFusedRawEndpoint.
Print Assumptions ArithmeticFusedRawEndpoint.realize.
