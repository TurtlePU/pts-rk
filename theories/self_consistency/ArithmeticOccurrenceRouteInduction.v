(** Bounded induction on an actual occurrence route from one fixed source.
    Clients prove an invariant only on the start, real pass and real copy. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticWitnessAssignments ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticTableAppend ArithmeticOccurrenceRouteInversion ArithmeticRankedOccurrenceInduction ArithmeticStrongInduction ArithmeticFactTransport ArithmeticCallBounds ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticOccurrenceRouteInduction.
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
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test.
Definition ready B (p:fs):=test B p Zero Zero Zero Zero Zero Zero.
Definition head (p:fs) d w n u a:=track p (width (p 12)) d w (p 14)(p 15)(p 16) n u a.
Definition output A (p:fs) d w n u a:=test A p d w n u a Zero.
Section Goal.
Variable A:ArithmeticRankedOccurrenceInduction.motive.
Local Notation out :=(output A).
Definition point (p:fs) d w n u a:=Imp (Le d (p 13))(Imp (head p d w n u a)(out p d w n u a)).
Definition row (p:fs) d:=alls 4 (p 0)(point (ren (fun i=>4+i) p)(up 4 d)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition property p:=row (ren S p)(Var 0).
Definition prior p d:=before (property p) d.
Lemma width_sub z f:st f (width z)=width (st f z).
Proof. unfold width,ArithmeticOccurrenceRoutes.code;cbn [subst_term];rewrite ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.

Lemma head_ren p d w n u a f:rename_formula f (head p d w n u a)=head (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold head;rewrite ArithmeticOccurrenceRoutes.track_ren,ArithmeticOccurrenceRouteLive.width_ren;reflexivity. Qed.
Lemma head_sub p d w n u a f:subst_formula f (head p d w n u a)=head (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a).
Proof. unfold head;rewrite ArithmeticOccurrenceRoutes.track_sub,width_sub;reflexivity. Qed.
Lemma point_ext p q d w n u a (E:forall i,p i=q i):point p d w n u a=point q d w n u a.
Proof. unfold point,head,track,output;repeat rewrite E;rewrite (ArithmeticRankedOccurrenceInduction.test_ext A _ q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma point_ren p d w n u a f:rename_formula f (point p d w n u a)=point (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold point;cbn [rename_formula];unfold output;rewrite head_ren,ArithmeticRankedOccurrenceInduction.test_rename;reflexivity. Qed.
Lemma point_sub p d w n u a f:subst_formula f (point p d w n u a)=point (sub f p)(st f d)(st f w)(st f n)(st f u)(st f a).
Proof. unfold point;cbn [subst_formula];unfold output;rewrite head_sub,ArithmeticRankedOccurrenceInduction.test_subst;reflexivity. Qed.
Lemma row_bounded p d:bounded (row p d).
Proof. apply alls_bounded;unfold point;apply bounded_imp;[constructor|apply bounded_imp;[apply ArithmeticCheckerFacts.fact_bounded|apply ArithmeticRankedOccurrenceInduction.test_bounded]]. Qed.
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
Definition use G p d w n u a (I:derives G (row p d))(D:derives G (Le d (p 13)))(O:derives G (head p d w n u a)):derives G (out p d w n u a).
Proof.
 pose (s:=fun i=>nth i [a;u;n;w] Zero);assert (B:forall i,derives G (Le (nth i [width(p 12);d;w;p 14;p 15;p 16;n;u;a] Zero)(p 0))) by (intro i;apply reflects;exact (ArithmeticCheckerFacts.field_bound G (p 1)(Succ(p 0)) Tree _ i O)).
 assert (F:forall i,i<4->derives G (Le (s i)(p 0))) by (intros [|[|[|[|i]]]] l;try lia;first [exact (B 8)|exact (B 7)|exact (B 6)|exact (B 2)]).
 pose proof (assigned 4 G _ _ s F I) as T;rewrite point_sub,assign_up,(point_ext _ p _ _ _ _ _ (fun i=>assign_up 4 s (p i))) in T;exact (imp_elim _ _ _ (imp_elim _ _ _ T D) O).
Defined.
Definition child G p D d w n u a (I:derives G (prior p D))(L:derives G (Le (Succ d) D))(H:derives G (Le d (p 13)))(S:derives G (head p d w n u a)):derives G (out p d w n u a).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ D d I L) as E;rewrite property_inst in E;exact (use _ _ _ _ _ _ _ E H S). Defined.
End Goal.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation sweep:=ArithmeticLiftedPassProgram.fact.
Record laws (A B:ArithmeticRankedOccurrenceInduction.motive):=Rules {
 initial:forall G p,derives G (ready B p)->derives G (output A p Zero Zero (p 14)(p 15)(p 16));
 swept:forall G p d w n u a u' a',derives G (ready B p)->derives G (Le (Succ d)(p 13))->derives G (head p d w n u a)->derives G (output A p d w n u a)->derives G (sweep (p 6)(p 7)n u a u' a')->derives G (output A p (Succ d) w n u' a');
 copied:forall G p d w n u a k x e u' a',derives G (ready B p)->derives G (Le (Succ d)(p 13))->derives G (head p d w (Succ n) u a)->derives G (output A p d w (Succ n) u a)->derives G (move (box p) k x e u a u' a')->derives G (output A p (Succ d)(ArithmeticOccurrenceRoutes.append(width(p 12))d w k x e)n u' a')
}.
Section Induction.
Variables A B:ArithmeticRankedOccurrenceInduction.motive.
Variable laws0:laws A B.
Local Abbreviation out:=(output A).
Local Abbreviation init:=(ready B).
Local Abbreviation ab:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation K:=ArithmeticOccurrenceRoutes.kind.
Local Abbreviation Start:=ArithmeticOccurrenceRoutes.Start.
Local Abbreviation Sweep:=ArithmeticOccurrenceRoutes.Sweep.
Local Abbreviation Copy:=ArithmeticOccurrenceRoutes.Copy.
Local Abbreviation data:=ArithmeticOccurrenceRouteInversion.data.
Local Abbreviation coords:=ArithmeticOccurrenceRoutes.arguments.
Local Ltac get V:=first [exact V|exact (and_left _ _ _ V)|let q:=constr:(and_right _ _ _ V) in get q].
Lemma inst_output p d w n u a t:inst t (out (ren S p) d w n u a)=out p (subst_term(replace_zero t)d)(subst_term(replace_zero t)w)(subst_term(replace_zero t)n)(subst_term(replace_zero t)u)(subst_term(replace_zero t)a).
Proof. unfold inst,output;rewrite ArithmeticRankedOccurrenceInduction.test_subst;apply ArithmeticRankedOccurrenceInduction.test_ext;intro i;apply instantiate_shift_term. Qed.
Definition align G p d w n u a D W N U A0 (eqd:derives G (Eq d D))(eqw:derives G (Eq w W))(eqn:derives G (Eq n N))(equ:derives G (Eq u U))(eqa:derives G (Eq a A0))(O:derives G (out p d w n u a)):derives G (out p D W N U A0).
Proof.
 pose proof (eq_subst G d D (out (ren S p)(Var 0)(shift_term w)(shift_term n)(shift_term u)(shift_term a)) eqd) as dd.
 pose proof (eq_subst G w W (out (ren S p)(shift_term D)(Var 0)(shift_term n)(shift_term u)(shift_term a)) eqw) as ww.
 pose proof (eq_subst G n N (out (ren S p)(shift_term D)(shift_term W)(Var 0)(shift_term u)(shift_term a)) eqn) as nn.
 pose proof (eq_subst G u U (out (ren S p)(shift_term D)(shift_term W)(shift_term N)(Var 0)(shift_term a)) equ) as uu.
 pose proof (eq_subst G a A0 (out (ren S p)(shift_term D)(shift_term W)(shift_term N)(shift_term U)(Var 0)) eqa) as aa.
 rewrite !inst_output in dd,ww,nn,uu,aa;cbn [subst_term replace_zero] in dd,ww,nn,uu,aa;rewrite !instantiate_shift_term in dd,ww,nn,uu,aa;exact (aa (uu (nn (ww (dd O))))).
Defined.
Definition fields (p:fs) d w n u a:=[width(p 12);d;w;p 14;p 15;p 16;n;u;a].
Definition agrees G p d w n u a k s:=forall i,derives G (Eq (nth i (coords k s) Zero)(nth i (fields p d w n u a) Zero)).
Definition first G p d w n u a s (M:derives G (init p))(E:agrees G p d w n u a Start s):derives G (out p d w n u a).
Proof.
 eapply align;[exact (E 1)|exact (E 2)|eapply transitivity;[apply symmetry;exact (E 3)|exact (E 6)]|eapply transitivity;[apply symmetry;exact (E 4)|exact (E 7)]|eapply transitivity;[apply symmetry;exact (E 5)|exact (E 8)]|exact (initial _ _ laws0 G p M)].
Defined.
Definition action G p d w n u a (copy:bool) s (M:derives G (init p))(H:derives G (Le d (p 13)))(I:derives G (prior A p d))
 (E:agrees G p d w n u a (if copy then Copy else Sweep) s)(O:derives G (data p (if copy then Copy else Sweep) s)):derives G (out p d w n u a).
Proof.
 assert (le:derives G (Le (Succ(s 1)) d)) by (eapply right_equality;[destruct copy;exact (E 1)|apply reflexive]).
 pose proof (transitive _ _ _ _ le H) as horizon;pose proof (ArithmeticCallBounds.forget_successor _ _ _ horizon) as before.
 assert (past:derives G (head p (s 1)(s 2)(if copy then Succ(s 6) else s 6)(s 7)(s 8))).
 { destruct copy;eapply ArithmeticFactTransport.transport;[|eapply and_left;exact O| |eapply and_left;exact O];repeat first [split|exact tt|apply eq_reflexivity|exact (E 0)|exact (E 3)|exact (E 4)|exact (E 5)]. }
 pose proof (child A _ _ _ _ _ _ _ _ I le before past) as ih;destruct copy.
 - eapply align;[exact (E 1)| |exact (E 6)|exact (E 7)|exact (E 8)|eapply (copied _ _ laws0);[exact M|exact horizon|exact past|exact ih|eapply and_right;exact O]].
   eapply transitivity;[|exact (E 2)];unfold ab,ArithmeticTableAppend.append;apply addition;[apply eq_reflexivity|apply multiplication;[apply exponential,multiplication;[apply symmetry;exact (E 0)|apply eq_reflexivity]|apply eq_reflexivity]].
 - eapply align;[exact (E 1)|exact (E 2)|exact (E 6)|exact (E 7)|exact (E 8)|eapply (swept _ _ laws0);[exact M|exact horizon|exact past|exact ih|eapply and_right;exact O]].
Defined.
Definition step G p d w n u a (T:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (init p))(H:derives G (Le d (p 13)))(I:derives G (prior A p d))(O:derives G (head p d w n u a)):derives G (out p d w n u a).
Proof.
 eapply (ArithmeticOccurrenceRouteInversion.invert G p (width(p 12)) d w (p 14)(p 15)(p 16) n u a);[exact T|exact O|].
 intros J g m k s E V;unfold output;rewrite ArithmeticRankedOccurrenceInduction.test_rename;pose proof (m _ M) as mm;unfold ready in mm;rewrite ArithmeticRankedOccurrenceInduction.test_rename in mm;pose proof (m _ I) as ii;rewrite prior_ren in ii.
 assert (e:agrees J (ren g p)(rn g d)(rn g w)(rn g n)(rn g u)(rn g a) k s).
 { intro i;pose proof (E i) as en;destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [nth] in en;try exact en.
   all: first [rewrite ArithmeticOccurrenceRouteLive.width_ren in en;exact en|destruct i;exact en]. }
 destruct k;[eapply first;[exact mm|exact e]|eapply (action _ _ _ _ _ _ _ false);[exact mm|exact (m _ H)|exact ii|exact e|exact V]|eapply (action _ _ _ _ _ _ _ true);[exact mm|exact (m _ H)|exact ii|exact e|exact V]].
Defined.
Definition at_row G p d (T:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (init p))(I:derives G (prior A p d)):derives G (row A p d).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 pose proof (push 4 (p 0) G _ M) as mm;unfold raise in mm;unfold ready in mm;rewrite ArithmeticRankedOccurrenceInduction.test_rename in mm;pose proof (push 4 (p 0) G _ I) as ii;unfold raise in ii;rewrite prior_ren in ii.
 pose proof (push 4 (p 0) G _ T) as tt;unfold raise,ArithmeticOccurrenceRoutes.tables in tt;rewrite ArithmeticOccurrenceRoutes.model_ren in tt.
 eapply step;[do 2 apply under;exact tt|do 2 apply under;exact mm|apply under,here|do 2 apply under;exact ii|apply here].
Defined.
Theorem run G p d w n u a (T:derives G (ArithmeticOccurrenceRoutes.tables p))(M:derives G (init p))(H:derives G (Le d (p 13)))(O:derives G (head p d w n u a)):derives G (out p d w n u a).
Proof.
 assert (whole:derives G (All (property A p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply row_bounded|];apply all_intro,imp_intro.
   eapply at_row;[pose proof (renaming _ _ S T) as tt;unfold ArithmeticOccurrenceRoutes.tables in tt;rewrite ArithmeticOccurrenceRoutes.model_ren in tt;apply under;exact tt|pose proof (renaming _ _ S M) as m;unfold ready in m;rewrite ArithmeticRankedOccurrenceInduction.test_rename in m;apply under;exact m|unfold ArithmeticInductionSyntax.past,ArithmeticInductionSyntax.insert;rewrite property_ren;apply here]. }
 pose proof (all_elim G _ d whole) as r;rewrite property_inst in r;exact (use A G p d w n u a r H O).
Qed.
End Induction.
End ArithmeticOccurrenceRouteInduction.
Print Assumptions ArithmeticOccurrenceRouteInduction.run.
