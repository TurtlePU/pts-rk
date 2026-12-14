(** Bounded induction on the length of a genuine path beginning at a
    lambda. The body may have a different action word because substitution
    lifts its argument and cutoff under this binder. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRetainedRouteSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation avail:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation live:=ArithmeticOccurrenceRouteLive.live.
Local Abbreviation tr:=ArithmeticOccurrenceRouteLive.triple.
Local Abbreviation track:=ArithmeticOccurrenceRoutes.track.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition pass (p:fs)(i:nat):=match i with 0=>p 7|1=>p 6|2=>p 8|3=>p 9|4=>p 10|_=>p 11 end.
Definition raw0 (p:fs):=lam (p 15)(p 16).
Definition old (p:fs):=bind (p 17)(p 18)(p 19)(p 20).
Definition seed (p:fs):=And (avail p (p 12)(p 13))(And (ArithmeticLiftedPassConstructors.tables (pass p))(And (ArithmeticOccurrenceCopyDescent.models (ArithmeticOccurrenceRouteSteps.copy_tables p))(And (tr (p 12)(p 14)(p 15)(p 19))(tr (p 12)(Succ(p 14))(p 16)(p 20))))).
Definition head (p:fs) d w n u a:=track p (width (p 12)) d w (p 14)(raw0 p)(old p) n u a.
Definition children (p:fs) d w n u a y v b c s:=And (Eq u (lam y v))(And (Eq a (bind (p 17)(p 18)b c))
 (And (live p (p 12) d w (p 14)(p 15)(p 19) n y b)(live p (p 12) d s (Succ(p 14))(p 16)(p 20)(Succ n) v c))).
Definition output (p:fs) d w n u a:=exists_block 5 (p 0)(children (ren (fun i=>5+i) p)(up 5 d)(up 5 w)(up 5 n)(up 5 u)(up 5 a)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition point (p:fs) d w n u a:=Imp (Le d (p 13))(Imp (head p d w n u a)(output p d w n u a)).
Definition row (p:fs) d:=alls 4 (p 0)(point (ren (fun i=>4+i) p)(up 4 d)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property p:=row (ren S p)(Var 0).
Definition prior p d:=before (property p) d.
Lemma width_sub z f:st f (width z)=width (st f z).
Proof. unfold width,ArithmeticOccurrenceRoutes.code;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Lemma live_sub p z d w m t l n u a f:subst_formula f (live p z d w m t l n u a)=live (sub f p)(st f z)(st f d)(st f w)(st f m)(st f t)(st f l)(st f n)(st f u)(st f a).
Proof. unfold live,ArithmeticOccurrenceRouteBudget.short,tr;cbn [subst_formula subst_term];rewrite ArithmeticOccurrenceRoutes.track_sub,width_sub;reflexivity. Qed.
Lemma live_ext p q z d w m t l n u a (E:forall i,p i=q i):live p z d w m t l n u a=live q z d w m t l n u a.
Proof. unfold live,track;rewrite (E 0),(E 1);reflexivity. Qed.
Lemma children_ext p q d w n u a y v b c s (E:forall i,p i=q i):children p d w n u a y v b c s=children q d w n u a y v b c s.
Proof. unfold children;repeat rewrite E;rewrite !(live_ext p q _ _ _ _ _ _ _ _ _ E);reflexivity. Qed.
Lemma children_ren p d w n u a y v b c s f:rename_formula f (children p d w n u a y v b c s)=children (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a)(rn f y)(rn f v)(rn f b)(rn f c)(rn f s).
Proof. unfold children;cbn [rename_formula];rewrite binary_rename,!ArithmeticOccurrenceRouteLive.live_ren;unfold bind;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma children_sub p d w n u a y v b c s f:subst_formula f (children p d w n u a y v b c s)=children (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a)(st f y)(st f v)(st f b)(st f c)(st f s).
Proof. unfold children;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,!live_sub;unfold bind;rewrite !ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma output_ext p q d w n u a (E:forall i,p i=q i):output p d w n u a=output q d w n u a.
Proof. unfold output;rewrite (E 0);f_equal;apply children_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma output_ren p d w n u a f:rename_formula f (output p d w n u a)=output (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold output;rewrite block_rename,children_ren,!up_rename;f_equal;apply children_ext;intro i;apply up_rename. Qed.
Lemma output_sub p d w n u a f:subst_formula f (output p d w n u a)=output (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a).
Proof. unfold output;rewrite ArithmeticGroundHornSyntax.block_subst,children_sub,!lifted_up;f_equal;apply children_ext;intro i;apply lifted_up. Qed.
Lemma head_ren p d w n u a f:rename_formula f (head p d w n u a)=head (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold head;rewrite ArithmeticOccurrenceRoutes.track_ren,ArithmeticOccurrenceRouteLive.width_ren;unfold raw0,old,bind;rewrite binary_rename,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma head_sub p d w n u a f:subst_formula f (head p d w n u a)=head (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a).
Proof. unfold head;rewrite ArithmeticOccurrenceRoutes.track_sub,width_sub;unfold raw0,old,bind;rewrite ArithmeticContextInsertionSyntax.binary_subst,!ArithmeticCallSyntax.pair_subst;reflexivity. Qed.
Lemma point_ext p q d w n u a (E:forall i,p i=q i):point p d w n u a=point q d w n u a.
Proof. unfold point,head,track,old,raw0;repeat rewrite E;rewrite (output_ext _ q _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren p d w n u a f:rename_formula f (point p d w n u a)=point (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold point;cbn [rename_formula];rewrite head_ren,output_ren;reflexivity. Qed.
Lemma point_sub p d w n u a f:subst_formula f (point p d w n u a)=point (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a).
Proof. unfold point;cbn [subst_formula];rewrite head_sub,output_sub;reflexivity. Qed.
Lemma row_bounded p d:bounded (row p d).
Proof. apply alls_bounded;unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply exists_bounded]];unfold children,live,ArithmeticOccurrenceRouteBudget.short,tr;repeat first [apply bounded_and|apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Lemma row_ext p q d (E:forall i,p i=q i):row p d=row q d.
Proof. unfold row;rewrite (E 0);f_equal;apply point_ext;intro i;unfold ren;rewrite E;reflexivity. Qed.
Lemma row_ren p d f:rename_formula f (row p d)=row (ren f p)(rn f d).
Proof. unfold row;rewrite all_block_rename,point_ren,up_rename;f_equal;apply point_ext;intro i;apply up_rename. Qed.
Lemma row_sub p d f:subst_formula f (row p d)=row (sub f p)(st f d).
Proof. unfold row;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,lifted_up;f_equal;apply point_ext;intro i;apply lifted_up. Qed.
Lemma property_inst p d:inst d (property p)=row p d.
Proof. unfold property,inst;rewrite row_sub;apply row_ext;intro i;apply instantiate_shift_term. Qed.
Lemma property_ren p f:rename_formula (lift_rename f)(property p)=property (ren f p).
Proof. unfold property;rewrite row_ren;apply row_ext;intro i;apply rename_shift. Qed.
Lemma prior_ren p d f:rename_formula f (prior p d)=prior (ren f p)(rn f d).
Proof. unfold prior;rewrite before_rename,property_ren;reflexivity. Qed.
Definition use G p d w n u a (I:derives G (row p d))(D:derives G (Le d (p 13)))(O:derives G (head p d w n u a)):derives G (output p d w n u a).
Proof.
 pose (s:=fun i=>nth i [a;u;n;w] Zero);assert (B:forall i,derives G (Le (nth i [width(p 12);d;w;p 14;raw0 p;old p;n;u;a] Zero)(p 0))) by (intro i;apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 1)(Succ(p 0)) Tree _ i O)).
 assert (F:forall i,i<4->derives G (Le (s i)(p 0))) by (intros [|[|[|[|i]]]] l;try lia;first [exact (B 8)|exact (B 7)|exact (B 6)|exact (B 2)]).
 pose proof (assigned 4 G _ _ s F I) as T;rewrite point_sub,assign_up,(point_ext _ p _ _ _ _ _ (fun i=>assign_up 4 s (p i))) in T;exact (imp_elim _ _ _ (imp_elim _ _ _ T D) O).
Defined.
Definition child G p D d w n u a (I:derives G (prior p D))(L:derives G (Le (Succ d) D))(H:derives G (Le d (p 13)))(S:derives G (head p d w n u a)):derives G (output p d w n u a).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ D d I L) as E;rewrite property_inst in E;exact (use _ _ _ _ _ _ _ E H S). Defined.
Definition open_output G p d w n u a Z (O:derives G (output p d w n u a))
 (go:forall K f y v b c s,ext G K f->derives K (children (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a) y v b c s)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact O];unfold raise;eapply (go _ (fun i=>5+i)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0));[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Definition pack G p d w n u a y v b c s (C:derives G (children p d w n u a y v b c s)):derives G (output p d w n u a).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ C))) as L;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ C))) as R.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ L))) as lt;pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ R))) as rt.
 pose (q:=fun i=>nth i [s;c;b;v;y] Zero);eapply (ArithmeticWitnessAssignments.witnesses G 5 (p 0) _ q).
 - intros [|[|[|[|[|i]]]]] H;try lia;apply reflects;first [exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 2 rt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 8 rt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 8 lt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 7 rt)|exact (ArithmeticCheckerFacts.field_bound G _ _ Tree _ 7 lt)].
 - rewrite children_sub,!assign_up,(children_ext _ p _ _ _ _ _ _ _ _ _ _ (fun i=>assign_up 5 q (p i)));exact C.
Defined.
End ArithmeticRetainedRouteSyntax.
Print Assumptions ArithmeticRetainedRouteSyntax.child.
