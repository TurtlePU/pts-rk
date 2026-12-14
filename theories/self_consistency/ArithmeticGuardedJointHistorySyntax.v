(** A reverse-history row states that the ordinary substitution at two
    matching operand digits has the prescribed endpoint after exactly the
    remaining greedy passes. All witnesses range over fixed finite tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticOrderDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticDigitSubstitution ArithmeticBoundedDigits
 ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax
 ArithmeticNormalHistoryConstructors ArithmeticDiscreteOrder ArithmeticGuardedSubstitutionSweep ArithmeticFusedZeroSelection ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGuardedJointHistorySyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition scoped W R n t:=fact R (Succ W) Scope [n;t].
Definition body_digit (p:nat->term) i b:=digitF (p 3)(Succ(p 2)) i b.
Definition arg_digit (p:nat->term) i a:=digitF (p 5)(Succ(p 4)) i a.
Definition data p i b a t u L:=And (Le i (p 1)) (And (body_digit p i b)(And (arg_digit p i a)
 (And (raw (p 6)(p 7)b a t)(And (scoped (p 11)(p 12)(Succ(p 0))b)(And (scoped (p 11)(p 12)(p 0)a)
 (And (scoped (p 11)(p 12)(p 0)t)(hist (p 8)(p 9)(p 0)t u i L))))))).
Definition point p i b a t u L:=Imp (data p i b a t u L)(Eq u (p 10)).
Definition box (p:nat->term):=ArithmeticFusedZeroSelection.sum [Exp(Succ(p 2)); Exp(Succ(p 4)); p 6; Exp(Succ(p 8)); ArithmeticNormalHistorySyntax.storage(p 8)].
Definition level p i:=alls 5 (box p)(point (ren (fun j=>5+j)p)(up 5 i)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition predicate p:=level (ren S p)(Var 0).
Lemma data_ren p i b a t u L f:rename_formula f (data p i b a t u L)=data (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L).
Proof. unfold data,body_digit,arg_digit,scoped,raw;cbn [rename_formula];rewrite !bounded_digit_rename,!fact_rename,ArithmeticNormalHistorySyntax.history_rename;reflexivity. Qed.
Lemma data_sub p i b a t u L f:subst_formula f (data p i b a t u L)=data (sub f p)(subst_term f i)(subst_term f b)(subst_term f a)(subst_term f t)(subst_term f u)(subst_term f L).
Proof. unfold data,body_digit,arg_digit,scoped,raw;cbn [subst_formula];rewrite !bounded_digit_subst,!fact_subst,ArithmeticNormalHistorySyntax.history_subst;reflexivity. Qed.
Lemma point_ren p i b a t u L f:rename_formula f (point p i b a t u L)=point (ren f p)(rn f i)(rn f b)(rn f a)(rn f t)(rn f u)(rn f L).
Proof. unfold point;cbn [rename_formula];rewrite data_ren;reflexivity. Qed.
Lemma point_sub p i b a t u L f:subst_formula f (point p i b a t u L)=point (sub f p)(subst_term f i)(subst_term f b)(subst_term f a)(subst_term f t)(subst_term f u)(subst_term f L).
Proof. unfold point;cbn [subst_formula];rewrite data_sub;reflexivity. Qed.
Lemma point_ext p q i b a t u L (h:forall j,p j=q j):point p i b a t u L=point q i b a t u L.
Proof. unfold point,data,body_digit,arg_digit;repeat rewrite h;reflexivity. Qed.
Lemma box_ren p f:rn f (box p)=box (ren f p).
Proof. unfold box,ArithmeticFusedZeroSelection.sum;cbn [fold_right rn];rewrite ArithmeticNormalHistorySyntax.storage_rename;reflexivity. Qed.
Lemma box_sub p f:subst_term f (box p)=box (sub f p).
Proof. unfold box,ArithmeticFusedZeroSelection.sum;cbn [fold_right subst_term];rewrite ArithmeticNormalHistorySyntax.storage_subst;reflexivity. Qed.
Lemma level_ext p q i (E:forall j,p j=q j):level p i=level q i.
Proof. unfold level,box;rewrite (E 2),(E 4),(E 6),(E 8);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma level_ren p i f:rename_formula f (level p i)=level (ren f p)(rn f i).
Proof. unfold level;rewrite all_block_rename,point_ren,box_ren,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma level_sub p i f:subst_formula f (level p i)=level (sub f p)(subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,box_sub,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma pred_inst p i:inst i (predicate p)=level p i.
Proof. unfold inst,predicate;rewrite level_sub;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma pred_next p:subst_formula next_subst (predicate p)=level (ren S p)(Succ(Var 0)).
Proof. unfold predicate;rewrite level_sub;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma level_bounded p i:bounded (level p i).
Proof. apply alls_bounded;unfold point,data,body_digit,arg_digit,scoped,raw;repeat first [apply bounded_imp|apply fact_bounded|apply digit_bounded|apply ArithmeticNormalHistorySyntax.history_bounded|constructor]. Qed.
Definition use G p i b a t u L (row:derives G (level p i))(d:derives G (data p i b a t u L)):derives G (Eq u (p 10)).
Proof.
 pose (s:=fun j:nat=>match j with 0=>L|1=>u|2=>t|3=>a|_=>b end).
 pose (d1:=and_right _ _ _ d);pose (d2:=and_right _ _ _ d1);pose (d3:=and_right _ _ _ d2);pose (d4:=and_right _ _ _ d3).
 pose (h:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ d4))).
 assert (small:forall j,j<5->derives G (Le (s j)(box p))).
 {intros [|[|[|[|[|j]]]]] hj;unfold s,box;try lia.
  - eapply transitive;[exact (ArithmeticNormalHistoryConstructors.table_storage _ _ _ _ _ _ _ _ h)|ArithmeticFusedZeroSelection.pick].
  - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ h))|ArithmeticFusedZeroSelection.pick].
  - eapply transitive;[exact (ArithmeticDiscreteOrder.reflects G t (p 6)(field_bound G (p 7)(Succ(p 6)) Substitute [Zero;a;b;t] 3 (and_left _ _ _ d3)))|ArithmeticFusedZeroSelection.pick].
  - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ (and_left _ _ _ d2))|ArithmeticFusedZeroSelection.pick].
  - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ (and_left _ _ _ d1))|ArithmeticFusedZeroSelection.pick]. }
 pose proof (assigned 5 G (box p) _ s small row) as H;rewrite point_sub,assign_up,(point_ext _ p _ _ _ _ _ _ (fun j=>assign_up 5 s (p j))) in H.
 exact (imp_elim _ _ _ H d).
Defined.
Definition introduce G p i (go:forall J f,mv G J f->forall b a t u L,derives J (data (ren f p)(rn f i)b a t u L)->derives J (Eq u (rn f (p 10)))):derives G (level p i).
Proof. unfold level;apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro;apply (go _ _ (ArithmeticFusedZeroFrameWitnesses.raised 5 (box p) G _) (Var 4)(Var 3)(Var 2)(Var 1)(Var 0));apply here. Defined.
End ArithmeticGuardedJointHistorySyntax.
Print Assumptions ArithmeticGuardedJointHistorySyntax.use.
