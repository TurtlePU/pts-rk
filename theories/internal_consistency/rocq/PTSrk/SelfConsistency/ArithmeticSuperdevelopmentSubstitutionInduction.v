(** Bounded induction on the literal source of a witnessed superdevelopment.
    Slots 0 and 1 hold its carrier and graph. The caller supplies a bounded
    predicate, stable under arithmetic renaming and substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticSuperdevelopmentSubstitutionInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticWorkerBodyParallelProgram.ArithmeticWorkerBodyParallelProgram.
Definition ren f (p:nat->term):=fun i=>rename_term f (p i).
Definition sub f (p:nat->term):=fun i=>subst_term f (p i).
Record motive:=Motive {
 test:(nat->term)->term->term->term->formula;
 test_bounded:forall p n t u,bounded (test p n t u);
 test_ext:forall p q n t u,(forall i,p i=q i)->test p n t u=test q n t u;
 test_rename:forall p n t u f,rename_formula f (test p n t u)=test (ren f p) (rename_term f n) (rename_term f t) (rename_term f u);
 test_subst:forall p n t u f,subst_formula f (test p n t u)=test (sub f p) (subst_term f n) (subst_term f t) (subst_term f u)}.
Definition observed (p:nat->term) n t u:=pass (p 0) (p 1) n t u.
Definition point A p n t u:=Imp (observed p n t u) (test A p n t u).
Definition at_code A p t:=ArithmeticBoundedQuantifierBlocks.alls 2 (p 0) (point A (ren (fun i=>2+i) p) (Var 1) (up 2 t) (Var 0)).
Definition property A p:=at_code A (ren S p) (Var 0).
Definition prior A p t:=before (property A p) t.
Lemma point_bounded A p n t u:bounded (point A p n t u).
Proof. apply bounded_imp;[apply fact_bounded|apply test_bounded]. Qed.
Lemma point_ext A p q n t u (E:forall i,p i=q i):point A p n t u=point A q n t u.
Proof. unfold point,observed;rewrite (E 0),(E 1),(test_ext A p q n t u E);reflexivity. Qed.
Lemma point_rename A p n t u f:rename_formula f (point A p n t u)=point A (ren f p) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold point,observed;cbn [rename_formula];rewrite pass_rename,test_rename;reflexivity. Qed.
Lemma point_subst A p n t u f:subst_formula f (point A p n t u)=point A (sub f p) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold point,observed;cbn [subst_formula];rewrite pass_subst,test_subst;reflexivity. Qed.
Lemma at_bounded A p t:bounded (at_code A p t).
Proof. apply alls_bounded,point_bounded. Qed.
Lemma at_ext A p q t (E:forall i,p i=q i):at_code A p t=at_code A q t.
Proof. unfold at_code;rewrite (E 0);f_equal;apply point_ext;intros i;unfold ren;rewrite E;reflexivity. Qed.
Lemma at_rename A p t f:rename_formula f (at_code A p t)=at_code A (ren f p) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma at_subst A p t f:subst_formula f (at_code A p t)=at_code A (sub f p) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst A p t:inst t (property A p)=at_code A p t.
Proof. unfold property,inst;rewrite at_subst;apply at_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_rename A p f:rename_formula (lift_rename f) (property A p)=property A (ren f p).
Proof. unfold property;rewrite at_rename;apply at_ext;intro i;apply rename_shift. Qed.
Lemma prior_rename A p t f:rename_formula f (prior A p t)=prior A (ren f p) (rename_term f t).
Proof. unfold prior;rewrite before_rename,property_rename;reflexivity. Qed.
Lemma past_property A p:past (property A p)=prior A (ren S p) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition use_at G A p t n u (P:derives G (at_code A p t)) (O:derives G (observed p n t u)):derives G (test A p n t u).
Proof.
 pose (s:=fun z=>match z with 0=>u|_=>n end).
 assert (HB:forall z,z<2->derives G (Le (s z) (p 0))).
 { intros [|[|z]] i;try lia;apply reflects;[exact (field_bound G (p 1) (Succ (p 0)) Context [n;t;u] 2 O)|exact (field_bound G (p 1) (Succ (p 0)) Context [n;t;u] 0 O)]. }
 pose proof (assigned 2 G (p 0) _ s HB P) as h;rewrite point_subst,assign_up in h;rewrite (point_ext A _ p _ _ _ (fun i=>assign_up 2 s (p i))) in h;exact (imp_elim _ _ _ h O).
Defined.
Definition child G A p t n a u (P:derives G (prior A p t)) (S0:derives G (Le (Succ a) t)) (O:derives G (observed p n a u)):derives G (test A p n a u).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t a P S0) as h;rewrite property_inst in h;exact (use_at G A p a n u h O). Defined.
Definition step G A p:=forall K f,ArithmeticFusedZeroFrameWitnesses.move G K f->forall q,
 (forall i,q i=rename_term f (p i))->forall n t u,derives K (prior A q t)->derives K (observed q n t u)->derives K (test A q n t u).
Definition all G A p (go:step G A p):derives G (All (property A p)).
Proof.
 apply course_of_values;[apply at_bounded|].
 apply all_intro,imp_intro,ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 set (q:=ren (fun i=>2+i) (ren S p)).
 match goal with |-derives ?C _=>assert (m:ArithmeticFusedZeroFrameWitnesses.move G C (fun i=>S (S (S i)))) end.
 { intros X h;apply under;pose proof (renaming _ _ S h) as r;
   pose proof (push 2 (shift_term (p 0)) _ _ (under _ (past (property A p)) _ r)) as rr;
   unfold raise in rr;rewrite ArithmeticDomainSyntax.rename_formula_comp in rr;exact rr. }
 eapply (go _ _ m q);[intros i;unfold q,ren;rewrite rename_term_comp;reflexivity| |apply here].
 pose proof (push 2 (shift_term (p 0)) _ _ (here (map shift_formula G) (past (property A p)))) as h;unfold raise in h;apply under.
 match goal with |-derives ?K _=>change (derives K (prior A (ren (fun i=>2+i) (ren S p)) (rename_term (fun i=>2+i) (Var 0)))) end.
 rewrite <-prior_rename,<-past_property;exact h.
Defined.
Theorem run G A p (go:step G A p) n t u (O:derives G (observed p n t u)):derives G (test A p n t u).
Proof. pose proof (all_elim G _ t (all G A p go)) as h;rewrite property_inst in h;exact (use_at G A p t n u h O). Qed.
End ArithmeticSuperdevelopmentSubstitutionInduction.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionInduction.run.
