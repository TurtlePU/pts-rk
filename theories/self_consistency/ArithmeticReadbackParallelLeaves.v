(** A literal sort or variable stays at that same code in every digit of
    its greedy history, including zero rounds and intermediate digits. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticTypedVariable ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticDigitSubstitution ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryRows ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticParallelPassObservation ArithmeticParallelPassFunctionality ArithmeticReadbackParallelNode ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticReadbackParallelLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Definition leaf (variable:bool) a:=unary (if variable then TVar else TSort) a.
Lemma leaf_rename variable a f:rename_term f (leaf variable a)=leaf variable (rename_term f a). Proof. apply ArithmeticArgumentPruning.unary_rename. Qed.
Definition fixed_step G p n t v variable a (M:derives G (frame p)) (O:derives G (actual p n t v)) (V:derives G (Eq t (leaf variable a))):derives G (Eq v (leaf variable a)).
Proof.
 eapply (ArithmeticParallelPassFunctionality.split_obs G p n (leaf variable a) v);[exact M|apply or_right;exact (ArithmeticReadbackParallelNode.retarget G p n t _ v V O)|apply imp_intro,symmetry,here|].
 intros K f m mode x y E;apply false_elim;rewrite leaf_rename in E;eapply (ArithmeticTreeDeductions.unary_distinct K (if variable then TVar else TSort) (tag mode));[destruct variable,mode;discriminate|exact E].
Defined.
Definition at_level (p:nat->term) (n:term) variable a l L j z i:=BAll (Exp (Succ(p 0))) (Imp (Le (shift_term j) (shift_term i)) (Imp (Le (shift_term i) (shift_term l)) (Imp (digitF (shift_term L) (Succ(shift_term(p 0))) (shift_term i) (Var 0)) (Imp (Eq (Var 0) (leaf variable (shift_term a))) (Eq (shift_term z) (leaf variable (shift_term a))))))).
Definition pred p (n:term) variable a l L j z:=at_level (ren S p) (shift_term n) variable (shift_term a) (shift_term l) (shift_term L) (shift_term j) (shift_term z) (Var 0).
Lemma at_rename (p:nat->term) (n:term) v a l L j z i f:rename_formula f (at_level p n v a l L j z i)=at_level (ren f p) (rename_term f n) v (rename_term f a) (rename_term f l) (rename_term f L) (rename_term f j) (rename_term f z) (rename_term f i).
Proof. unfold at_level,BAll;cbn [rename_formula rename_term];rewrite bounded_digit_rename;cbn [rename_term];rewrite !leaf_rename,!rename_shift;reflexivity. Qed.
Lemma at_subst (p:nat->term) (n:term) v a l L j z i f:subst_formula f (at_level p n v a l L j z i)=at_level (sub f p) (subst_term f n) v (subst_term f a) (subst_term f l) (subst_term f L) (subst_term f j) (subst_term f z) (subst_term f i).
Proof. unfold at_level,BAll,leaf;cbn [subst_formula subst_term];rewrite bounded_digit_subst;cbn [subst_term];rewrite !ArithmeticTypedVariable.unary_subst,!ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma at_ext p q n v a l L j z i (E:p 0=q 0):at_level p n v a l L j z i=at_level q n v a l L j z i. Proof. unfold at_level;rewrite E;reflexivity. Qed.
Definition use G p n v a l L j z i x (H:derives G (at_level p n v a l L j z i)) (J:derives G (Le j i)) (I:derives G (Le i l)) (D:derives G (digitF L (Succ(p 0)) i x)) (E:derives G (Eq x (leaf v a))):derives G (Eq z (leaf v a)).
Proof. pose proof (all_elim _ _ x H) as P;unfold inst in P;cbn [subst_formula subst_term replace_zero] in P;unfold leaf in P;rewrite bounded_digit_subst,!ArithmeticTypedVariable.unary_subst in P;cbn [subst_term replace_zero] in P;rewrite !instantiate_shift_term in P.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ P (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)) J) I) D) E).
Defined.
Definition build G p n v a l L j z i
 (go:forall K f,mv G K f->forall x,derives K (Le (rename_term f j) (rename_term f i))->derives K (Le (rename_term f i) (rename_term f l))->derives K (digitF (rename_term f L) (Succ(rename_term f(p 0))) (rename_term f i) x)->derives K (Eq x (leaf v (rename_term f a)))->derives K (Eq (rename_term f z) (leaf v (rename_term f a)))):derives G (at_level p n v a l L j z i).
Proof. apply all_intro;do 5 apply imp_intro;match goal with |-derives ?K _=>assert (m:mv G K S) by (intros F H;do 5 apply under;apply renaming;exact H) end;eapply (go _ S m (Var 0));[do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Defined.
Theorem digit G p n variable a y l L j z (M:derives G (frame p)) (H:derives G (hist (p 0) (p 5) n (leaf variable a) y l L)) (J:derives G (Le j l)) (D:derives G (digitF L (Succ(p 0)) j z)):derives G (Eq z (leaf variable a)).
Proof.
 assert (A:derives G (All (pred p n variable a l L j z))).
 { apply induct.
   - unfold pred,at_level;apply bounded_all;repeat first [apply bounded_imp|apply digit_bounded|constructor].
   - unfold pred,inst;rewrite at_subst,!instantiate_shift_term,(at_ext _ p _ _ _ _ _ _ _ _ (instantiate_shift_term Zero (p 0))).
     apply build;intros K f m x ji il dx e.
     pose proof (m _ D) as ds;rewrite bounded_digit_rename in ds;cbn [rename_term] in ds.
     eapply transitivity;[eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply ArithmeticNormalHistoryTraversal.digit_index;[eapply forward;[apply arithmetic,order_zero|exact ji]|exact ds]|exact dx]|exact e].
   - unfold pred at 2;rewrite at_subst,!ArithmeticOrderDeductions.next_shift,(at_ext _ (ren S p) _ _ _ _ _ _ _ _ (ArithmeticOrderDeductions.next_shift (p 0))).
     apply all_intro,imp_intro.
     match goal with |-derives ?K _=>assert (m:mv G K S) by (intros F X;apply under,renaming;exact X) end.
     apply build;intros K f h x ji il dx e.
     pose proof (h _ (here _ _)) as ih;unfold pred in ih;rewrite at_rename in ih.
     pose (p2:=ren f (ren S p));pose (i:=rename_term f (Var 0)).
     pose proof (h _ (m _ M)) as mm;rewrite !frame_rename in mm.
     pose proof (h _ (m _ H)) as hh;rewrite !ArithmeticNormalHistorySyntax.history_rename in hh;cbn [rename_term] in hh.
     pose proof (h _ (m _ D)) as ds;rewrite !bounded_digit_rename in ds;cbn [rename_term] in ds.
     eapply or_elim;[exact (forward _ _ _ (arithmetic _ _ (order_successor _ _)) ji)| |].
     + pose (q:=ArithmeticParallelHistoryInvariantSyntax.Config (p2 0) (p2 5) (rename_term f (shift_term n)) (rename_term f (shift_term L)) (rename_term f (shift_term l)) (rename_term f (shift_term y)) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero)).
       eapply (ArithmeticParallelHistoryInvariant.open_previous _ q i x);[apply under;exact il|apply under;eapply ArithmeticNormalHistorySyntax.trace_rows;exact hh|apply under;exact dx|].
       intros C g t u du ou;cbn [rename_formula];rewrite leaf_rename.
       pose proof (t _ (under _ _ _ ih)) as ii;rewrite at_rename in ii.
       eapply (use C _ _ _ _ _ _ _ _ _ u ii).
       * exact (t _ (here _ _)).
       * apply ArithmeticCallBounds.forget_successor;exact (t _ (under _ _ _ il)).
       * exact du.
       * eapply (fixed_step C (ren g p2) _ (rename_term g x) u);[pose proof (t _ (under _ _ _ mm)) as m3;rewrite frame_rename in m3;exact m3|exact ou|pose proof (t _ (under _ _ _ e)) as ee;cbn [rename_formula] in ee;rewrite leaf_rename in ee;exact ee].
     + eapply transitivity;[eapply ArithmeticNormalHistoryTraversal.digit_unique;[eapply ArithmeticNormalHistoryTraversal.digit_index;[apply here|apply under;exact ds]|apply under;exact dx]|apply under;exact e]. }
 pose proof (all_elim _ _ l A) as aa;unfold pred,inst in aa;rewrite at_subst,!instantiate_shift_term,(at_ext _ p _ _ _ _ _ _ _ _ (instantiate_shift_term l (p 0))) in aa.
 eapply (use G _ _ _ _ _ _ _ _ _ _ aa);[exact J|apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact H|apply eq_reflexivity].
Qed.
End ArithmeticReadbackParallelLeaves.
Print Assumptions ArithmeticReadbackParallelLeaves.digit.
