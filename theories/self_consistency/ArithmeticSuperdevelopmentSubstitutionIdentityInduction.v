(** Strong induction on the literal code of a scoped body. The local algebra
    receives the same bound and tables in both children under every binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticScopeViews ArithmeticNormalConstructors ArithmeticParallelPassShapes ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSuperdevelopmentSubstitutionIdentityInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassShapes.ArithmeticParallelPassShapes ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition scoped (p:nat->term) m t:=fact (p 5) (Succ (p 4)) Scope [m;t].
Definition point A p m t:=Imp (scoped p m t) (test A p m t t).
Definition at_code A (p:nat->term) t:=ArithmeticBoundedQuantifierBlocks.alls 1 (p 4) (point A (ren (fun i=>1+i) p) (Var 0) (up 1 t)).
Definition property A p:=at_code A (ren Datatypes.S p) (Var 0).
Lemma point_ext A p q n t (e:forall i,p i=q i):point A p n t=point A q n t.
Proof. unfold point,scoped;rewrite (e 4),(e 5),(test_ext A p q n t t e);reflexivity. Qed.
Lemma point_rename A p n t f:rename_formula f (point A p n t)=point A (ren f p) (rename_term f n) (rename_term f t).
Proof. unfold point,scoped;cbn [rename_formula];rewrite test_rename,fact_rename;reflexivity. Qed.
Lemma point_subst A p n t f:subst_formula f (point A p n t)=point A (sub f p) (subst_term f n) (subst_term f t).
Proof. unfold point,scoped;cbn [subst_formula];rewrite test_subst,fact_subst;reflexivity. Qed.
Lemma at_ext A p q t (e:forall i,p i=q i):at_code A p t=at_code A q t.
Proof. unfold at_code;rewrite (e 4);f_equal;apply point_ext;intro i;unfold ren;rewrite e;reflexivity. Qed.
Lemma at_rename A p t f:rename_formula f (at_code A p t)=at_code A (ren f p) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma at_subst A p t f:subst_formula f (at_code A p t)=at_code A (sub f p) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst A p t:inst t (property A p)=at_code A p t.
Proof. unfold property,inst;rewrite at_subst;apply at_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_rename A p f:rename_formula (lift_rename f) (property A p)=property A (ren f p).
Proof. unfold property;rewrite at_rename;apply at_ext;intro i;apply rename_shift. Qed.
Definition use_at G A p n t (F:derives G (at_code A p t)) (S:derives G (scoped p n t)):derives G (test A p n t t).
Proof. pose proof (assigned 1 G (p 4) _ (fun _=>n) (fun _ _=>reflects G n (p 4) (field_bound G (p 5) (Succ (p 4)) Scope [n;t] 0 S)) F) as H.
 rewrite point_subst,assign_up,(point_ext A _ p _ _ (fun i=>assign_up 1 (fun _=>n) (p i))) in H;exact (imp_elim _ _ _ H S). Defined.
Definition child G A p n t u (I:derives G (before (property A p) t)) (B:derives G (Le (Succ u) t)) (S:derives G (scoped p n u)):derives G (test A p n u u).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t u I B) as H;rewrite property_inst in H;exact (use_at _ _ _ _ _ H S). Defined.
Lemma diagonal_inst A p n u:inst u (test A (ren Datatypes.S p) (shift_term n) (Var 0) (Var 0))=test A p n u u.
Proof. unfold inst;rewrite test_subst,instantiate_shift_term;apply test_ext;intro i;apply instantiate_shift_term. Qed.
Definition transport G A p n t u (E:derives G (Eq t u)) (H:derives G (test A p n t t)):derives G (test A p n u u).
Proof. pose proof (eq_subst G t u (test A (ren Datatypes.S p) (shift_term n) (Var 0) (Var 0))) as r;rewrite !diagonal_inst in r;exact (r E H). Defined.
Definition children (G:list formula) A p (s:form) n a b:Type:=match s with leaf _=>unit|node k=>(derives G (test A p n a a)*derives G (test A p (next k n) b b))%type end.
Definition algebra G A (p:nat->term):=forall K f,move G K f->forall q,(forall i,q i=rename_term f (p i))->forall s n a b,children K A q s n a b->derives K (test A q n (term_of s a b) (term_of s a b)).
Definition lift G A p K f (mv:move G K f) (F:algebra G A p):algebra K A (ren f p).
Proof. intros J g h q e s n a b c;eapply (F J (fun i=>g (f i)));[intros X x;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (h _ (mv _ x))|intro i;rewrite e;apply rename_term_comp|exact c]. Defined.
Definition step G A p m t (M:derives G (model (p 4) (p 5) (Succ (p 4)))) (I:derives G (before (property A p) t)) (S0:derives G (scoped p m t)) (F:algebra G A p):derives G (test A p m t t).
Proof.
 apply (ArithmeticParallelPassShapes.inspect G (p 4) (p 5) m t);[exact M|exact S0|].
 intros K f s a b mv E;rewrite test_rename;eapply transport;[apply symmetry;exact E|].
 eapply (F K f mv (ren f p) (fun _=>eq_refl) s);destruct s as [v|k];[exact tt|].
 pose proof (mv _ M) as mm;rewrite model_rename in mm.
 pose proof (mv _ S0) as ss;unfold scoped in ss;rewrite fact_rename in ss;cbn [map rename_term] in ss.
 pose proof (ArithmeticScopeViews.node_children K k _ _ _ a b mm (two_equal K _ _ Scope _ _ _ _ (eq_reflexivity _ _) E ss)) as sc.
 pose proof (mv _ I) as ii;rewrite before_rename,property_rename in ii.
 split;[eapply child;[exact ii|eapply right_equality;[apply symmetry;exact E|apply first_bound]|eapply and_left;exact sc]|eapply child;[exact ii|eapply right_equality;[apply symmetry;exact E|apply second_bound]|eapply and_right;exact sc]].
Defined.
Definition at_step G A p t (M:derives G (model (p 4) (p 5) (Succ (p 4)))) (I:derives G (before (property A p) t)) (F:algebra G A p):derives G (at_code A p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply step;[| |apply here|].
 - pose proof (push 1 (p 4) G _ M) as h;unfold raise in h;rewrite model_rename in h;apply under;exact h.
 - pose proof (push 1 (p 4) G _ I) as h;unfold raise in h;rewrite before_rename,property_rename in h;apply under;exact h.
 - eapply lift;[intros X h;apply under;exact (push 1 (p 4) G X h)|exact F].
Defined.
Theorem on_scoped G A p m t (M:derives G (model (p 4) (p 5) (Succ (p 4)))) (S0:derives G (scoped p m t)) (F:algebra G A p):derives G (test A p m t t).
Proof.
 assert (all:derives G (All (property A p))).
 { apply course_of_values;[apply alls_bounded,bounded_imp;[apply fact_bounded|apply test_bounded]|].
   apply all_intro,imp_intro;eapply at_step.
   - pose proof (renaming _ _ Datatypes.S M) as h;rewrite model_rename in h;apply under;exact h.
   - unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;apply here.
   - eapply lift;[intros X h;apply under,renaming;exact h|exact F]. }
 pose proof (all_elim G _ t all) as h;rewrite property_inst in h;exact (use_at _ _ _ _ _ h S0).
Qed.
End ArithmeticSuperdevelopmentSubstitutionIdentityInduction.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionIdentityInduction.on_scoped.
