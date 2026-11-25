(** The first edge of each source redex history is exactly an original
    substitution of its normalized argument into its normalized body. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticTypedEnvironment ArithmeticTypedEnvironmentSyntax
 ArithmeticReadbackNodeCases ArithmeticParallelPassNodeView ArithmeticParallelPassNodeAgreement ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax
 ArithmeticParallelPassFunctionality ArithmeticParallelPassEffect ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelRoot ArithmeticWorkerBodyParallelProgram
 ArithmeticParallelPassBounds ArithmeticParallelPassShared ArithmeticParallelPassData ArithmeticParallelRoundSyntax ArithmeticParallelRoundStep
 ArithmeticTypedSourceParallelEntries ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerRowSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedFacts
 ArithmeticDigitSubstitution ArithmeticSourceModelWitnesses ArithmeticDomainDeductions ArithmeticOriginalModelExistence ArithmeticSourceLocations ArithmeticNormalStepProgram
 ArithmeticClauseAssignments ArithmeticInductionSyntax ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticArgumentPruning ArithmeticLambdaWorkerProfile ArithmeticNormalHistoryTraversal ArithmeticDiscreteOrder.
Module ArithmeticTypedSourceParallelContractum.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax.
Local Abbreviation root:=ArithmeticWorkerBodyParallelRoot.root.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition same_value G p q n t u (M:derives G (frame p)) (N:derives G (frame q)) (F:derives G (fixed p n t))
 (O:derives G (obs q n t u)):derives G (Eq u t).
Proof. eapply (ArithmeticParallelPassFunctionality.observed G q p n t);[exact N|exact M|exact O|apply or_left,and_intro;[exact F|apply eq_reflexivity]]. Defined.
Definition lambda_value G p q n a t v (M:derives G (frame p)) (N:derives G (frame q))
 (A:derives G (fixed p n a)) (T:derives G (fixed p (Succ n) t)) (O:derives G (obs q n (binary TLam a t) v)):derives G (Eq v (binary TLam a t)).
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G q LamNode n a t v);[eapply ArithmeticParallelPassNodeView.node;[exact N|exact O]|].
 intros K g m x y det;cbn [rename_formula];rewrite binary_rename.
 pose proof (m _ M) as mm;rewrite frame_rename in mm;pose proof (m _ N) as nn;rewrite frame_rename in nn.
 pose proof (m _ A) as aa;rewrite fixed_rename in aa;pose proof (m _ T) as tt;rewrite fixed_rename in tt.
 eapply transitivity;[exact (and_right _ _ _ (and_right _ _ _ det))|].
 apply binary_equal;eapply same_value;[exact mm|exact nn|exact aa|get det|exact mm|exact nn|exact tt|get det].
Defined.
Definition from_effect G q a t x v (H:derives G (effect q (binary TLam a t) x v)):derives G (contracted q t x v).
Proof.
 eapply or_elim;[exact H|apply false_elim;eapply imp_elim;[eapply and_left;apply here|apply ArithmeticTypedEnvironment.lambda_intro]|].
 eapply eliminate;[|apply here];unfold raise;rewrite contracted_rename.
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as B end.
 pose proof (and_left _ _ _ B) as E;unfold up in E;rewrite binary_rename in E.
 eapply ArithmeticFactTransport.transport;[|eapply and_right;exact B];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|split;[apply eq_reflexivity|exact tt]]]].
 apply symmetry;eapply binary_second;exact E.
Defined.
Theorem first G p q n a t x v (M:derives G (frame p)) (N:derives G (frame q)) (A:derives G (fixed p n a))
 (T:derives G (fixed p (Succ n) t)) (X:derives G (fixed p n x)) (O:derives G (actual q n (root a t x) v)):
 derives G (contracted q t x v).
Proof.
 eapply (ArithmeticParallelPassNodeAgreement.open_view G q AppNode n (binary TLam a t) x v);[eapply ArithmeticParallelPassNodeView.node;[exact N|apply or_right;exact O]|].
 intros K g m a1 x1 det;rewrite contracted_rename.
 pose proof (m _ M) as mm;rewrite frame_rename in mm;pose proof (m _ N) as nn;rewrite frame_rename in nn.
 pose proof (m _ A) as aa;rewrite fixed_rename in aa;pose proof (m _ T) as tt;rewrite fixed_rename in tt;pose proof (m _ X) as xx;rewrite fixed_rename in xx.
 pose proof (and_left _ _ _ det) as f1;rewrite binary_rename in f1.
 eapply (from_effect _ _ (rename_term g a));eapply ArithmeticParallelPassEffect.transport;[eapply lambda_value;[exact mm|exact nn|exact aa|exact tt|exact f1]|
 eapply same_value;[exact mm|exact nn|exact xx|exact (and_left _ _ _ (and_right _ _ _ det))]|exact (and_right _ _ _ (and_right _ _ _ det))].
Qed.
Definition source P H i:=nth i [Zero;syntax_table P;syntax_bound P;normal_table P;normal_bound P;H;syntax_table P;Succ (syntax_bound P)] Zero.
Definition shared M (p:nat->term) i:=nth i [ArithmeticParallelPassBounds.runs M;p 1;ArithmeticParallelPassBounds.raw M;p 3;ArithmeticParallelPassBounds.forms M;p 4;p 2;Succ (ArithmeticParallelPassBounds.scopes M)] Zero.
Definition shared_model G M p (P:derives G (ArithmeticParallelPassBounds.ready M p)):derives G (frame (shared M p)).
Proof. unfold frame;apply and_intro;[get P|apply and_intro;get P]. Defined.
Definition prepare G P (q:nat->term) n a t x v (M:derives G (conditions P)) (N:derives G (frame q))
 (A:derives G (normal P n a)) (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x))
 (O:derives G (actual q n (root a t x) v)):derives G (contracted q t x v).
Proof.
 pose proof (renaming _ _ S M) as mm;rewrite conditions_rename in mm;pose proof (renaming _ _ S N) as nn;rewrite frame_rename in nn.
 pose proof (renaming _ _ S A) as aa;rewrite normal_rename in aa;pose proof (renaming _ _ S T) as tt;rewrite normal_rename in tt;pose proof (renaming _ _ S X) as xx;rewrite normal_rename in xx.
 pose proof (renaming _ _ S O) as oo;rewrite actual_rename,ArithmeticWorkerBodyParallelRoot.root_rename in oo.
 eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G Zero (syntax_table P) (Succ (syntax_bound P)) (normal_table P) (Succ (normal_bound P)))|].
 unfold shift_formula;rewrite contracted_rename.
 eapply (first _ (source (rename_parameters S P) (Var 0)));[unfold frame;apply and_intro;[apply original_model;apply under;exact mm|apply and_intro;[apply normal_model;apply under;exact mm|eapply and_right;apply here]]|apply under;exact nn|
 apply or_left,under;exact aa|apply or_left,under;exact tt|apply or_left,under;exact xx|apply under;exact oo].
Defined.
Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Definition next_value q n t x L r end0 y:=And (ArithmeticBoundedDigits.digitF L (ArithmeticNormalHistorySyntax.width (q 0)) r y)
 (And (contracted q t x y) (prefix (q 0) (q 5) n y end0 r)).
Definition next q n t x L r end0:=BEx (q 0) (next_value (ren S q) (shift_term n) (shift_term t) (shift_term x) (shift_term L) (shift_term r) (shift_term end0) (Var 0)).
Lemma next_value_rename q n t x L r end0 y f:rename_formula f (next_value q n t x L r end0 y)=next_value (ren f q) (rename_term f n) (rename_term f t) (rename_term f x) (rename_term f L) (rename_term f r) (rename_term f end0) (rename_term f y).
Proof. unfold next_value;cbn [rename_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,contracted_rename,ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.
Lemma next_rename q n t x L r end0 f:rename_formula f (next q n t x L r end0)=next (ren f q) (rename_term f n) (rename_term f t) (rename_term f x) (rename_term f L) (rename_term f r) (rename_term f end0).
Proof. unfold next,BEx;cbn [rename_formula];rewrite next_value_rename,!ArithmeticFormulaActions.rename_shift;unfold next_value,contracted,ren,ArithmeticNormalHistorySyntax.width;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma next_inst q n t x L r end0 y:inst y (next_value (ren S q) (shift_term n) (shift_term t) (shift_term x) (shift_term L) (shift_term r) (shift_term end0) (Var 0))=next_value q n t x L r end0 y.
Proof. unfold inst,next_value,contracted,ren,ArithmeticNormalHistorySyntax.width;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,fact_subst;unfold prefix,BEx;cbn [subst_formula];rewrite ArithmeticNormalHistorySyntax.history_subst;cbn [map subst_term replace_zero];repeat first [rewrite ArithmeticEquality.instantiate_shift_term|rewrite ArithmeticDigitSubstitution.lift_shift|rewrite ArithmeticNormalHistorySyntax.storage_subst];reflexivity. Qed.
Definition next_intro G q n t x L r end0 y (B:derives G (Le y (q 0))) (D:derives G (ArithmeticBoundedDigits.digitF L (ArithmeticNormalHistorySyntax.width (q 0)) r y))
 (F:derives G (contracted q t x y)) (R:derives G (prefix (q 0) (q 5) n y end0 r)):derives G (next q n t x L r end0).
Proof. unfold next,BEx;eapply ex_intro with (t:=y);unfold inst;cbn [subst_formula subst_term replace_zero];rewrite ArithmeticEquality.instantiate_shift_term;fold (inst y (next_value (ren S q) (shift_term n) (shift_term t) (shift_term x) (shift_term L) (shift_term r) (shift_term end0) (Var 0)));rewrite next_inst;apply and_intro;[exact B|apply and_intro;[exact D|apply and_intro;assumption]]. Defined.
Definition trim G q n t end0 L r y (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n t end0 (Succ r) L))
 (Y:derives G (ArithmeticBoundedDigits.digitF L (ArithmeticNormalHistorySyntax.width (q 0)) r y)):derives G (prefix (q 0) (q 5) n y end0 r).
Proof.
 pose proof (successor_right G r r (reflexive G r)) as LT.
 eapply ArithmeticLambdaWorkerProfile.trim;[eapply transitive;[exact LT|eapply ArithmeticNormalHistorySyntax.length_bound;exact H]|eapply ArithmeticNormalHistorySyntax.initial;exact H|exact Y|].
 eapply ArithmeticNormalHistoryTraversal.shorten;[exact LT|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H].
Defined.
Theorem history G P q n a t x end0 r L (M:derives G (conditions P)) (N:derives G (frame q))
 (A:derives G (normal P n a)) (T:derives G (normal P (Succ n) t)) (X:derives G (normal P n x))
 (H:derives G (ArithmeticNormalHistorySyntax.history (q 0) (q 5) n (root a t x) end0 (Succ r) L)):
 derives G (next q n t x L r end0).
Proof.
 pose proof (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H) as hd.
 pose proof (ArithmeticNormalHistoryRows.use_rows _ _ _ _ _ _ r (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H) (reflexive _ _)) as Y.
 pose (f:=fun i=>2+i).
 pose proof (push 2 (q 0) G _ H) as hh;unfold raise in hh;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticWorkerBodyParallelRoot.root_rename in hh.
 pose proof (push 2 (q 0) G _ hd) as D1;unfold raise in D1;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticWorkerBodyParallelRoot.root_rename in D1.
 pose proof (push 2 (q 0) G _ M) as mm;unfold raise in mm;rewrite conditions_rename in mm.
 pose proof (push 2 (q 0) G _ N) as nn;unfold raise in nn;rewrite frame_rename in nn.
 pose proof (push 2 (q 0) G _ A) as aa;unfold raise in aa;rewrite normal_rename in aa.
 pose proof (push 2 (q 0) G _ T) as tt;unfold raise in tt;rewrite normal_rename in tt.
 pose proof (push 2 (q 0) G _ X) as xx;unfold raise in xx;rewrite normal_rename in xx.
 eapply eliminate;[|exact Y];unfold raise;rewrite next_rename.
 match goal with |-derives (?F::?C) _=>pose proof (here C F) as V end.
 assert (EQ:derives _ (Eq (Var 1) (root (up 2 a) (up 2 t) (up 2 x)))) by (eapply ArithmeticTowerRowSyntax.digit_unique;[eapply and_left;exact V|apply under;exact D1]).
 eapply (next_intro _ _ _ _ _ _ _ _ (Var 0));[apply under;exact (ArithmeticClauseAssignments.variable_bound 2 (q 0) G 0 ltac:(lia))|get V| |eapply trim;[apply under;exact hh|get V]].
 eapply (prepare _ (rename_parameters f P) (ren f q));[apply under;exact mm|apply under;exact nn|apply under;exact aa|apply under;exact tt|apply under;exact xx|].
 eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ (and_right _ _ _ V))];split;[apply eq_reflexivity|split;[exact EQ|split;[apply eq_reflexivity|exact Datatypes.tt]]].
Qed.
End ArithmeticTypedSourceParallelContractum.
Print Assumptions ArithmeticTypedSourceParallelContractum.first.
Print Assumptions ArithmeticTypedSourceParallelContractum.history.
