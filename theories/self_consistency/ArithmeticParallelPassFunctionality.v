(** A literal greedy sweep is functional across independently chosen finite
    checker, normal-form and pass tables, including their Normal shortcut. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassNodeView ArithmeticParallelPassUniquenessSyntax ArithmeticParallelPassNodeAgreement.
Module ArithmeticParallelPassFunctionality.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHornProofs ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation
 ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax.ArithmeticParallelPassUniquenessSyntax.
Definition on_nodes G t B:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall k a b,
 derives K (Eq (rename_term f t) (binary (tag k) a b))->derives K (rename_formula f B).
Definition binary_case r G p n t v B k z (A:ArithmeticHornProofs.head (body r)=query (Var 0) (binary (tag k) (Var 1) (Var 2)) z)
 (go:on_nodes G t B):ArithmeticParallelPassNodeView.wrap r G p n t v B.
Proof.
 unfold ArithmeticParallelPassNodeView.wrap,branch,raise.
 eapply (go _ _ (ArithmeticFusedZeroFrameWitnesses.raised (local_count (body r)) (p 0) G _) k (Var 1) (Var 2)).
 apply symmetry;exact (argument _ r (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) Context
 [Var 0;binary (tag k) (Var 1) (Var 2);z] [n;t;v] 1 A (here _ _)).
Defined.
Definition branches G p n t v B (go:on_nodes G t B) (S0:derives G (structural_at p n t v)):derives G B.
Proof.
 eapply (run structural G (p 0) (p 1) (Succ (p 2)) (p 5) (Succ (p 0)) (query n t v));[|exact S0].
 unfold structural;repeat split;try exact tt.
 all: first [eapply binary_case with (k:=PiNode);[reflexivity|exact go]|eapply binary_case with (k:=LamNode);[reflexivity|exact go]|eapply binary_case with (k:=AppNode);[reflexivity|exact go]].
Defined.
Definition split_obs G p n t v B (M:derives G (frame p)) (O:derives G (obs p n t v))
 (fixed_case:derives G (Imp (Eq t v) B)) (go:on_nodes G t B):derives G B.
Proof.
 eapply or_elim;[exact (unfold_obs G p n t v M O)|eapply imp_elim;[apply under;exact fixed_case|eapply and_right;apply here]|].
 eapply (branches _ p n t v);[|apply here].
 intros K f m;eapply go;intros H S0;apply m,under;exact S0.
Defined.
Definition can_node G p q n t v w (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t))
 (L:derives G (obs p n t v)) (R:derives G (obs q n t w)):on_nodes G t (Eq v w).
Proof.
 intros K f m k a b E.
 pose proof (m _ M) as mm;rewrite frame_rename in mm;pose proof (m _ N) as nn;rewrite frame_rename in nn.
 pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii.
 pose proof (m _ L) as ll;rewrite obs_rename in ll;pose proof (m _ R) as rr;rewrite obs_rename in rr.
 exact (ArithmeticParallelPassNodeAgreement.node _ _ _ k _ _ a b _ _ mm nn ii E ll rr).
Defined.
Definition point_step G p q n t v w (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t))
 (L:derives G (obs p n t v)) (R:derives G (obs q n t w)):derives G (Eq v w).
Proof.
 eapply (split_obs G p n t v);[exact M|exact L| |exact (can_node G p q n t v w M N I L R)].
 apply imp_intro;eapply (split_obs _ q n t w);[apply under;exact N|apply under;exact R| |].
 - apply imp_intro;eapply transitivity;[apply symmetry;apply under,here|apply here].
 - eapply can_node;[apply under;exact M|apply under;exact N|apply under;exact I|apply under;exact L|apply under;exact R].
Defined.
Definition at_step G p q t (M:derives G (frame p)) (N:derives G (frame q)) (I:derives G (before (property p q) t)):
 derives G (at_code p q t).
Proof.
 pose proof (push 3 (limit p q) G _ M) as mm;unfold raise in mm;rewrite frame_rename in mm.
 pose proof (push 3 (limit p q) G _ N) as nn;unfold raise in nn;rewrite frame_rename in nn.
 pose proof (push 3 (limit p q) G _ I) as ii;unfold raise in ii;rewrite before_rename,property_rename in ii.
 apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
 eapply point_step;[do 2 apply under;exact mm|do 2 apply under;exact nn|do 2 apply under;exact ii|apply under,here|apply here].
Defined.
Definition all_unique G p q (M:derives G (frame p)) (N:derives G (frame q)):derives G (All (property p q)).
Proof.
 apply course_of_values;[apply at_bounded|].
 pose proof (renaming _ _ S M) as mm;rewrite frame_rename in mm;pose proof (renaming _ _ S N) as nn;rewrite frame_rename in nn.
 apply all_intro,imp_intro;eapply at_step;[apply under;exact mm|apply under;exact nn|rewrite <-past_property;apply here].
Defined.
Theorem observed G p q n t v w (M:derives G (frame p)) (N:derives G (frame q))
 (L:derives G (obs p n t v)) (R:derives G (obs q n t w)):derives G (Eq v w).
Proof. pose proof (all_elim G _ t (all_unique G p q M N)) as I;rewrite property_inst in I;exact (use_at G p q t n v w I L R). Qed.
Theorem agree G p q n t v w (M:derives G (frame p)) (N:derives G (frame q))
 (L:derives G (actual p n t v)) (R:derives G (actual q n t w)):derives G (Eq v w).
Proof. eapply (observed G p q n t);[exact M|exact N|apply or_right;exact L|apply or_right;exact R]. Qed.
Theorem normal_fixed G p q n t v (M:derives G (frame p)) (N:derives G (frame q))
 (F:derives G (fixed p n t)) (R:derives G (actual q n t v)):derives G (Eq t v).
Proof. eapply (observed G p q n t);[exact M|exact N|apply or_left,and_intro;[exact F|apply eq_reflexivity]|apply or_right;exact R]. Qed.
Theorem sort_fixed G p n a v (M:derives G (frame p)) (O:derives G (actual p n (unary TSort a) v)):
 derives G (Eq (unary TSort a) v).
Proof.
 eapply (split_obs G p n (unary TSort a) v);[exact M|apply or_right;exact O|apply imp_intro,here|].
 intros K f m k x y E;apply false_elim;eapply (ArithmeticTreeDeductions.unary_distinct K TSort (tag k));[destruct k;discriminate|exact E].
Qed.
End ArithmeticParallelPassFunctionality.
Print Assumptions ArithmeticParallelPassFunctionality.agree.
Print Assumptions ArithmeticParallelPassFunctionality.normal_fixed.
Print Assumptions ArithmeticParallelPassFunctionality.sort_fixed.
