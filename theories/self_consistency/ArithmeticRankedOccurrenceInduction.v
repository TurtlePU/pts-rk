(** A bounded course-of-values induction on an actual stamped occurrence.
    Its constructor algebra receives the two literal child stamps, together
    with the supplied predicate for each strictly smaller child. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.
Module ArithmeticRankedOccurrenceInduction.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Record motive:=Motive {
 test:fs->term->term->term->term->term->term->formula;
 test_bounded:forall p d n t l g h,bounded (test p d n t l g h);
 test_ext:forall p q d n t l g h,(forall j,p j=q j)->test p d n t l g h=test q d n t l g h;
 test_rename:forall p d n t l g h f,rename_formula f (test p d n t l g h)=test (ren f p) (rename_term f d) (rename_term f n) (rename_term f t) (rename_term f l) (rename_term f g) (rename_term f h);
 test_subst:forall p d n t l g h f,subst_formula f (test p d n t l g h)=test (sub f p) (subst_term f d) (subst_term f n) (subst_term f t) (subst_term f l) (subst_term f g) (subst_term f h)}.
Definition point A p t d n l g h:=Imp (entry p d n t l g h) (test A p d n t l g h).
Definition row A (p:fs) t:=alls 5 (p 0) (point A (ren (fun j=>5+j) p) (up 5 t) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition property A p:=row A (ren S p) (Var 0).
Lemma point_ext A p q t d n l g h (E:forall j,p j=q j):point A p t d n l g h=point A q t d n l g h.
Proof. unfold point,entry;rewrite (E 0),(E 1), (test_ext A _ q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_rename A p t d n l g h f:rename_formula f (point A p t d n l g h)=point A (ren f p) (rename_term f t) (rename_term f d) (rename_term f n) (rename_term f l) (rename_term f g) (rename_term f h).
Proof. unfold point,entry;cbn [rename_formula];rewrite fact_rename,test_rename;reflexivity. Qed.
Lemma point_subst A p t d n l g h f:subst_formula f (point A p t d n l g h)=point A (sub f p) (subst_term f t) (subst_term f d) (subst_term f n) (subst_term f l) (subst_term f g) (subst_term f h).
Proof. unfold point,entry;cbn [subst_formula];rewrite fact_subst,test_subst;reflexivity. Qed.
Lemma row_ext A p q t (E:forall j,p j=q j):row A p t=row A q t.
Proof. unfold row;rewrite (E 0);f_equal;apply point_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma row_rename A p t f:rename_formula f (row A p t)=row A (ren f p) (rename_term f t).
Proof. unfold row;rewrite all_block_rename,point_rename,up_rename;f_equal;apply point_ext;intro j;apply up_rename. Qed.
Lemma row_subst A p t f:subst_formula f (row A p t)=row A (sub f p) (subst_term f t).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,lifted_up;f_equal;apply point_ext;intro j;apply lifted_up. Qed.
Lemma property_inst A p t:inst t (property A p)=row A p t.
Proof. unfold property,inst;rewrite row_subst;apply row_ext;intro j;apply instantiate_shift_term. Qed.
Lemma property_rename A p f:rename_formula (lift_rename f) (property A p)=property A (ren f p).
Proof. unfold property;rewrite row_rename;apply row_ext;intro j;apply rename_shift. Qed.
Definition use G A p d n t l g h (H:derives G (row A p t)) (E:derives G (entry p d n t l g h)):derives G (test A p d n t l g h).
Proof.
 pose (s:=fun i=>nth i [h;g;l;n;d] Zero);assert (field:forall i,derives G (Le (nth i [d;n;t;l;g;h] Zero) (p 0))) by (intros i;apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [d;n;t;l;g;h] i E)).
 assert (B:forall j,j<5->derives G (Le (s j) (p 0))) by (intros [|[|[|[|[|j]]]]] z;try lia;first [exact (field 5)|exact (field 4)|exact (field 3)|exact (field 1)|exact (field 0)]).
 pose proof (assigned 5 G _ _ s B H) as r;rewrite point_subst,assign_up,(point_ext A _ p _ _ _ _ _ _ (fun j=>assign_up 5 s (p j))) in r;exact (imp_elim _ _ _ r E).
Defined.
Definition child G A p t d n x l g h (I:derives G (before (property A p) t)) (LT:derives G (Le (Succ x) t)) (O:derives G (entry p d n x l g h)):derives G (test A p d n x l g h).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ t x I LT) as rr;rewrite property_inst in rr;exact (use _ _ _ _ _ _ _ _ _ rr O). Defined.
Definition mapped G A k p (s:fs):Type:=match k with Leaf _=>unit|_=>(
 derives G (test A p (s 0) (s 1) (s 2) (s 4) (s 6) (first_flag k s)) *
 derives G (test A p (s 0) (next (node k) (s 1)) (s 3) (s 5) (s 7) (second_flag k s)))%type end.
Definition children G A k p s t (I:derives G (before (property A p) t)) (E:derives G (Eq (source k s) t)) (F:data G k p s):mapped G A k p s.
Proof. destruct k as [v|v|v];[exact tt| |];destruct F as [a b];split.
 all: eapply child;[exact I|eapply right_equality;[exact E|first [apply first_bound|apply second_bound]]|first [exact a|exact b]].
Defined.
Definition local K A (p:fs):=forall k (s:fs) d n t l g h,
 (forall i,i<arity k->derives K (Le (s i) (p 0)))->
 derives K (Eq (s 0) d)->derives K (Eq (s 1) n)->derives K (Eq (source k s) t)->
 derives K (Eq (stamp k s) l)->derives K (Eq (grade k s) g)->derives K (Eq (flag k) h)->
 derives K (constraints k s)->data K k p s->mapped K A k p s->derives K (entry p d n t l g h)->
 derives K (test A p d n t l g h).
Definition algebra G A (p:fs):=forall K f,ext G K f->local K A (ren f p).
Definition compose G K J f g (m:ext G K f) (v:ext K J g):ext G J (fun i=>g(f i)).
Proof. intros X x;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;exact (v _ (m _ x)). Defined.
Definition at_step G A p t (F:derives G (model_at p)) (I:derives G (before (property A p) t))
 (one:forall K f,ext G K f->forall d n t l g h,derives K (before (property A (ren f p)) t)->derives K (entry (ren f p) d n t l g h)->derives K (test A (ren f p) d n t l g h)):derives G (row A p t).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;set (f:=fun i=>5+i).
 match goal with |-derives ?K _=>assert (m:ext G K f) by (intros X x;apply under,push;exact x) end.
 eapply (one _ f m);[pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii;exact ii|apply here].
Defined.
Definition local_ext G A p q (E:forall j,p j=q j) (L:local G A p):local G A q.
Proof.
 intros k s d n t l g h B ed en et el eg eh C F I O;rewrite <-(test_ext A p q _ _ _ _ _ _ E).
 eapply (L k s d n t l g h);[intros j e;rewrite (E 0);exact (B j e)|exact ed|exact en|exact et|exact el|exact eg|exact eh|exact C| | |unfold entry in O|-*;rewrite (E 0),(E 1);exact O].
 - destruct k as [[]|[]|[]];cbn [data] in F|-*.
   1-2: rewrite (E 2),(E 3);exact F.
   all:unfold left,right,entry in F|-*;rewrite (E 0),(E 1);exact F.
 - destruct k as [v|v|v];[exact tt| |];destruct I as [i j];split.
   all:rewrite (test_ext A p q _ _ _ _ _ _ E);assumption.
Defined.
Definition lift G A p K f (m:ext G K f) (L:algebra G A p):algebra K A (ren f p).
Proof. intros J g v;eapply (local_ext J A (ren (fun i=>g (f i)) p));[intro i;symmetry;apply ArithmeticEquality.rename_term_comp|exact (L J _ (compose G K J f g m v))]. Defined.
Definition lift_model G p K f (m:ext G K f) (M:derives G (model_at p)):derives K (model_at (ren f p)).
Proof. pose proof (m _ M) as h;unfold model_at in h|-*;rewrite model_rename in h;exact h. Defined.
Definition one G A p d n t l g h (M:derives G (model_at p)) (L:algebra G A p)
 (I:derives G (before (property A p) t)) (O:derives G (entry p d n t l g h)):derives G (test A p d n t l g h).
Proof.
 eapply (invert G p d n t l g h);[exact M|exact O|];intros K f m k s B ed en et el eg eh C F;rewrite test_rename.
 pose proof (m _ I) as ii;rewrite before_rename,property_rename in ii.
 pose proof (m _ O) as o;unfold entry in o;rewrite fact_rename in o;exact (L K f m k s _ _ _ _ _ _ B ed en et el eg eh C F (children K A k (ren f p) s _ ii et F) o).
Defined.
Definition each G A p t (M:derives G (model_at p)) (L:algebra G A p) (I:derives G (before (property A p) t)):derives G (row A p t).
Proof. eapply at_step;[exact M|exact I|];intros K f m d n x l g h i o;exact (one K A (ren f p) d n x l g h (lift_model G p K f m M) (lift G A p K f m L) i o). Defined.
Theorem run G A p d n t l g h (M:derives G (model_at p)) (L:algebra G A p) (O:derives G (entry p d n t l g h)):derives G (test A p d n t l g h).
Proof.
 assert (all:derives G (All (property A p))).
 { apply course_of_values;[apply alls_bounded;unfold point;apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply test_bounded]|].
   apply all_intro,imp_intro;match goal with |-derives (?F::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F) end.
   eapply each;[exact (lift_model G p _ S m M)|exact (lift G A p _ S m L)|unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;apply here]. }
 pose proof (all_elim G _ t all) as r;rewrite property_inst in r;exact (use G A p d n t l g h r O).
Qed.
End ArithmeticRankedOccurrenceInduction.
Print Assumptions ArithmeticRankedOccurrenceInduction.run.
