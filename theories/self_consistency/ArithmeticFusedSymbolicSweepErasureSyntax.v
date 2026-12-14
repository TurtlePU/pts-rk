(** Bounded induction for comparing a decorated sweep against an independent
    ordinary observation, including the latter's normal shortcut. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticFormulaActions ArithmeticInductionSyntax
 ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSymbolicSweepErasureSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
 ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Definition width (p q:fs):=Add (p 0)(radius q).
Definition point p q t n l u a v:=Imp (seen p n t l u a)(Imp (obs q n t v)(Eq u v)).
Definition row p q t:=alls 5 (width p q)(point (ren (fun i=>5+i) p)(ren (fun i=>5+i) q)(up 5 t)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property p q:=row (ren S p)(ren S q)(Var 0).
Definition prior p q t:=before (property p q) t.
Lemma point_ext p P q Q t n l u a v (e:forall i,p i=P i)(d:forall i,q i=Q i):
 point p q t n l u a v=point P Q t n l u a v.
Proof. unfold point,seen;rewrite (e 1),(e 0),(ArithmeticParallelPassUniquenessSyntax.obs_ext _ _ _ _ _ d);reflexivity. Qed.
Lemma point_ren p q t n l u a v f:rename_formula f (point p q t n l u a v)=point (ren f p)(ren f q)(rn f t)(rn f n)(rn f l)(rn f u)(rn f a)(rn f v).
Proof. unfold point,seen;cbn [rename_formula];rewrite ArithmeticLiftedPassProgram.fact_ren,ArithmeticParallelPassObservation.obs_rename;reflexivity. Qed.
Lemma point_sub p q t n l u a v f:subst_formula f (point p q t n l u a v)=point (sub f p)(sub f q)(st f t)(st f n)(st f l)(st f u)(st f a)(st f v).
Proof. unfold point,seen;cbn [subst_formula];rewrite ArithmeticLiftedPassProgram.fact_sub,ArithmeticParallelPassObservation.obs_subst;reflexivity. Qed.
Lemma row_bounded p q t:bounded (row p q t).
Proof. apply alls_bounded,bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply bounded_imp;[apply ArithmeticParallelPassObservation.obs_bounded|constructor]]. Qed.
Lemma row_ext p P q Q t (e:forall i,p i=P i)(d:forall i,q i=Q i):row p q t=row P Q t.
Proof. unfold row,width,radius;rewrite (e 0),(d 0),(d 4);f_equal;apply point_ext;intro i;unfold ren;[rewrite e|rewrite d];reflexivity. Qed.
Lemma row_ren p q t f:rename_formula f (row p q t)=row (ren f p)(ren f q)(rn f t).
Proof. unfold row;rewrite all_block_rename,point_ren,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma row_sub p q t f:subst_formula f (row p q t)=row (sub f p)(sub f q)(st f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst p q t:inst t (property p q)=row p q t.
Proof. unfold property,inst;rewrite row_sub;apply row_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren p q f:rename_formula (lift_rename f)(property p q)=property (ren f p)(ren f q).
Proof. unfold property;rewrite row_ren;apply row_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren p q t f:rename_formula f (prior p q t)=prior (ren f p)(ren f q)(rn f t).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition use G p q n t l u a v (I:derives G (row p q t))(L:derives G (seen p n t l u a))(R:derives G (obs q n t v)):derives G (Eq u v).
Proof.
 assert (left:forall i,derives G (Le (nth i [n;t;l;u;a] Zero)(width p q))) by (intro i;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 1)(Succ(p 0)) Shift [n;t;l;u;a] i L)|apply ArithmeticAdditionCancellation.extend_right]).
 pose (s:=fun i=>nth i [v;a;u;l;n] Zero).
 assert (w:forall i,i<5->derives G (Le (s i)(width p q))).
 { intros [|[|[|[|[|i]]]]] h;try lia;try first [exact (left 4)|exact (left 3)|exact (left 2)|exact (left 0)].
   eapply transitive;[exact (ArithmeticParallelPassViewSyntax.field G q n t v 2 R)|apply ArithmeticDigitBounds.extend_left]. }
 pose proof (assigned 5 G _ _ s w I) as z;rewrite point_sub,assign_up,(point_ext _ p _ q _ _ _ _ _ _ (fun i=>assign_up 5 s (p i)) (fun i=>assign_up 5 s (q i))) in z;exact (imp_elim _ _ _ (imp_elim _ _ _ z L) R).
Defined.
Definition child G p q t n x l u a v (I:derives G (prior p q t))(d:derives G (Le (Succ x) t))(L:derives G (seen p n x l u a))(R:derives G (obs q n x v)):derives G (Eq u v).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t x I d) as r;rewrite property_inst in r;exact (use _ _ _ _ _ _ _ _ _ r L R). Defined.
End ArithmeticFusedSymbolicSweepErasureSyntax.
Print Assumptions ArithmeticFusedSymbolicSweepErasureSyntax.child.
