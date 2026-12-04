From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticGreedyWalkWitness ArithmeticGreedyWalkBranches ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax ArithmeticParallelPassFunctionality ArithmeticParallelPassNodeAgreement ArithmeticParallelPassNodeView ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticGreedyWalkInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticGreedyWalkWitness.ArithmeticGreedyWalkWitness.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation bin q:=(binary (tag q)).
Definition point p t n v:=Imp (obs p n t v) (certificate p n t v).
Definition at_code p t:=alls 2 (radius p) (point (ren (fun j=>2+j) p) (up 2 t) (Var 1) (Var 0)).
Definition prop p:=at_code (ren S p) (Var 0).
Lemma point_ext p q t n v (E:forall i,p i=q i):point p t n v=point q t n v.
Proof. unfold point;rewrite (ArithmeticParallelPassUniquenessSyntax.obs_ext p q n t v E),(certificate_ext p q n t v E);reflexivity. Qed.
Lemma at_ext p q t (E:forall i,p i=q i):at_code p t=at_code q t.
Proof. unfold at_code,radius;rewrite (E 0),(E 4);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma point_rename p t n v f:rename_formula f (point p t n v)=point (ren f p) (rename_term f t) (rename_term f n) (rename_term f v). Proof. unfold point;cbn [rename_formula];rewrite ArithmeticParallelPassObservation.obs_rename,certificate_rename;reflexivity. Qed.
Lemma at_rename p t f:rename_formula f (at_code p t)=at_code (ren f p) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma point_subst p t n v f:subst_formula f (point p t n v)=point (sub f p) (subst_term f t) (subst_term f n) (subst_term f v). Proof. unfold point;cbn [subst_formula];rewrite ArithmeticParallelPassObservation.obs_subst,certificate_subst;reflexivity. Qed.
Lemma at_subst p t f:subst_formula f (at_code p t)=at_code (sub f p) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma prop_rename p f:rename_formula (lift_rename f) (prop p)=prop (ren f p). Proof. unfold prop;rewrite at_rename;apply at_ext;intro j;apply rename_shift. Qed.
Lemma prop_inst p t:inst t (prop p)=at_code p t. Proof. unfold inst,prop;rewrite at_subst;apply at_ext;intro j;apply instantiate_shift_term. Qed.
Lemma at_bounded p t:bounded (at_code p t). Proof. apply alls_bounded,bounded_imp;[apply ArithmeticParallelPassObservation.obs_bounded|apply certificate_bounded]. Qed.
Definition use G p t n v (I:derives G (at_code p t)) (O:derives G (obs p n t v)):derives G (certificate p n t v).
Proof. pose (s:=fun j:nat=>match j with 0=>v|_=>n end);assert (B:forall j,j<2->derives G (Le (s j) (radius p))) by (intros [|[|j]] H;[exact (ArithmeticParallelPassViewSyntax.field G p n t v 2 O)|exact (ArithmeticParallelPassViewSyntax.field G p n t v 0 O)|lia]).
 pose proof (assigned 2 _ _ _ s B I) as a;rewrite point_subst,assign_up,(point_ext _ p _ _ _ (fun j=>assign_up 2 s (p j))) in a;exact (imp_elim _ _ _ a O). Defined.
Definition child G p t n a v (I:derives G (before (prop p) t)) (L:derives G (Le (Succ a) t)) (O:derives G (obs p n a v)):derives G (certificate p n a v).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ _ _ I L) as A;rewrite prop_inst in A;exact (use G p a n v A O). Defined.
Definition retarget G p n t a v (E:derives G (Eq t a)) (O:derives G (obs p n t v)):derives G (obs p n a v).
Proof. pose proof (eq_subst G t a (obs (ren S p) (shift_term n) (Var 0) (shift_term v))) as P;unfold inst in P;rewrite !ArithmeticParallelPassObservation.obs_subst,!instantiate_shift_term,(ArithmeticParallelPassUniquenessSyntax.obs_ext _ p _ _ _ (fun j=>instantiate_shift_term t (p j))),(ArithmeticParallelPassUniquenessSyntax.obs_ext _ p _ _ _ (fun j=>instantiate_shift_term a (p j))) in P;exact (P E O). Defined.
Definition node G p t n v q a b (M:derives G (frame p)) (I:derives G (before (prop p) t)) (O:derives G (obs p n t v)) (E:derives G (Eq t (bin q a b))):derives G (certificate p n t v).
Proof.
 pose proof (retarget _ _ _ _ _ _ E O) as h;pose proof (ArithmeticParallelPassNodeView.node G p q n a b v M h) as view.
 eapply (ArithmeticParallelPassNodeAgreement.open_view _ _ _ _ _ _ _ _ view);intros K f m x y D;rewrite certificate_rename.
 pose proof (m _ I) as ih;rewrite before_rename,prop_rename in ih;pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq;pose proof (m _ h) as oo;rewrite ArithmeticParallelPassObservation.obs_rename,binary_rename in oo.
 eapply change;[apply symmetry;exact eq|];eapply ArithmeticGreedyWalkBranches.node;[exact oo|exact D|eapply (child _ _ _ _ _ _ ih);[eapply right_equality;[apply symmetry;exact eq|apply first_bound]|eapply and_left;exact D]|eapply (child _ _ _ _ _ _ ih);[eapply right_equality;[apply symmetry;exact eq|apply second_bound]|eapply and_left;eapply and_right;exact D]].
Defined.
Definition step G p t n v (M:derives G (frame p)) (I:derives G (before (prop p) t)) (O:derives G (obs p n t v)):derives G (certificate p n t v).
Proof. eapply (ArithmeticParallelPassFunctionality.split_obs G p n t v);[exact M|exact O|apply imp_intro;apply identity;[apply under;exact O|apply here]|].
 intros K f m q a b eq;rewrite certificate_rename;pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;pose proof (m _ I) as ii;rewrite before_rename,prop_rename in ii;pose proof (m _ O) as oo;rewrite ArithmeticParallelPassObservation.obs_rename in oo;eapply node;[exact mm|exact ii|exact oo|exact eq].
Defined.
Theorem serialize G p n t u (M:derives G (frame p)) (O:derives G (obs p n t u)):derives G (certificate p n t u).
Proof.
 assert (A:derives G (All (prop p))).
 {apply ArithmeticStrongInduction.course_of_values;[apply at_bounded|]. apply all_intro,imp_intro.
  match goal with |-derives (?A::?K) _=>assert (m:mv G (A::K) S) by (intros X H;apply under,renaming;exact H);
   assert (p0:derives (A::K) (before (prop (ren S p)) (Var 0))) by
    (assert (E:past (prop p)=before (prop (ren S p)) (Var 0)) by (unfold past,ArithmeticInductionSyntax.insert;rewrite prop_rename;reflexivity);exact (eq_rect _ (fun X=>derives (A::K) X) (here _ _) _ E)) end.
  pose proof (m _ M) as mm;rewrite ArithmeticParallelPassObservation.frame_rename in mm;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
  match goal with |-derives (?B::?C) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 2 (radius (ren S p)) (past (prop p)::map shift_formula G) B) as h end.
  eapply (step _ (ren (fun i=>2+i) (ren S p)) (up 2 (Var 0)) (Var 1) (Var 0));[pose proof (h _ mm) as m2;rewrite ArithmeticParallelPassObservation.frame_rename in m2;exact m2|pose proof (h _ p0) as i2;rewrite before_rename,prop_rename in i2;exact i2|apply here]. }
 pose proof (all_elim _ _ t A) as a;rewrite prop_inst in a;exact (use _ _ _ _ _ a O).
Qed.
End ArithmeticGreedyWalkInduction.
Print Assumptions ArithmeticGreedyWalkInduction.serialize.
