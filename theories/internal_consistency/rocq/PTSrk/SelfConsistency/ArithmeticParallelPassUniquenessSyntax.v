(** The induction index is the original numeric term. The two observed facts
    supply every bound needed to instantiate the uniqueness assertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.
Module ArithmeticParallelPassUniquenessSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
 ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticParallelPassObservation.ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax.ArithmeticParallelPassViewSyntax.
Definition limit p q:=Add (radius p) (radius q).
Definition point p q t n v w:=Imp (obs p n t v) (Imp (obs q n t w) (Eq v w)).
Definition at_code p q t:=alls 3 (limit p q)
 (point (ren (fun i=>3+i) p) (ren (fun i=>3+i) q) (up 3 t) (Var 2) (Var 1) (Var 0)).
Definition property p q:=at_code (ren S p) (ren S q) (Var 0).
Lemma obs_ext p p' n t v (E:forall i,p i=p' i):obs p n t v=obs p' n t v.
Proof. unfold obs,same,fixed,plain,actual;rewrite (E 0),(E 3),(E 4),(E 5);reflexivity. Qed.
Lemma point_ext p p' q q' t n v w (E:forall i,p i=p' i) (D:forall i,q i=q' i):
 point p q t n v w=point p' q' t n v w.
Proof. unfold point;rewrite (obs_ext _ _ _ _ _ E),(obs_ext _ _ _ _ _ D);reflexivity. Qed.
Lemma point_rename p q t n v w f:rename_formula f (point p q t n v w)=
 point (ren f p) (ren f q) (rename_term f t) (rename_term f n) (rename_term f v) (rename_term f w).
Proof. unfold point;cbn [rename_formula];rewrite !obs_rename;reflexivity. Qed.
Lemma point_subst p q t n v w f:subst_formula f (point p q t n v w)=
 point (sub f p) (sub f q) (subst_term f t) (subst_term f n) (subst_term f v) (subst_term f w).
Proof. unfold point;cbn [subst_formula];rewrite !obs_subst;reflexivity. Qed.
Lemma at_bounded p q t:bounded (at_code p q t).
Proof. apply alls_bounded,bounded_imp;[apply obs_bounded|apply bounded_imp;[apply obs_bounded|constructor]]. Qed.
Lemma at_ext p p' q q' t (E:forall i,p i=p' i) (D:forall i,q i=q' i):
 at_code p q t=at_code p' q' t.
Proof. unfold at_code,limit,radius;rewrite (E 0),(E 4),(D 0),(D 4);f_equal;apply point_ext;intros i;unfold ren;[rewrite E|rewrite D];reflexivity. Qed.
Lemma at_rename p q t f:rename_formula f (at_code p q t)=at_code (ren f p) (ren f q) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intros i;apply up_rename. Qed.
Lemma at_subst p q t f:subst_formula f (at_code p q t)=at_code (sub f p) (sub f q) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,ArithmeticGroundHornSyntax.lifted_up;f_equal;apply point_ext;intro i;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma property_inst p q t: inst t (property p q)=at_code p q t.
Proof. unfold property,inst;rewrite at_subst;apply at_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_rename p q f:rename_formula (lift_rename f) (property p q)=property (ren f p) (ren f q).
Proof. unfold property;rewrite at_rename;apply at_ext;intro i;apply rename_shift. Qed.
Lemma past_property p q:past (property p q)=before (property (ren S p) (ren S q)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G p q t n v w (P:derives G (at_code p q t))
 (A:derives G (obs p n t v)) (B:derives G (obs q n t w)):derives G (Eq v w).
Proof.
 pose (s:=fun z=>match z with 0=>w|1=>v|_=>n end).
 assert (HB:forall z,z<3->derives G (Le (s z) (limit p q))).
 { intros [|[|[|z]]] Hz;try lia;unfold s,limit;eapply transitive.
   - exact (field G q n t w 2 B).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (field G p n t v 2 A).
   - apply ArithmeticAdditionCancellation.extend_right.
   - exact (field G p n t v 0 A).
   - apply ArithmeticAdditionCancellation.extend_right. }
 pose proof (assigned 3 G (limit p q) _ s HB P) as U;rewrite point_subst,assign_up in U.
 rewrite (point_ext _ p _ q _ _ _ _ (fun i=>assign_up 3 s (p i)) (fun i=>assign_up 3 s (q i))) in U.
 exact (imp_elim _ _ _ (imp_elim _ _ _ U A) B).
Defined.
Definition prior G p q t a (P:derives G (before (property p q) t)) (S0:derives G (Le (Succ a) t)):derives G (at_code p q a).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a P S0) as U;rewrite property_inst in U;exact U. Defined.
End ArithmeticParallelPassUniquenessSyntax.
