(** Compose a stable one-step head strip through an arbitrary original
    counted path by bounded induction. The returned path only counts
    surviving steps and carries a development from the actual endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticFormulaActions ArithmeticClauseRenaming ArithmeticClauseAssignments ArithmeticInductionSyntax ArithmeticStrongInduction ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticDigitSubstitution ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHeadPathProgram ArithmeticHeadPathFront ArithmeticWorkerBodyParallelProgram ArithmeticGuardedHeadStripSyntax ArithmeticGuardedHeadStripRows
 ArithmeticFusedSymbolicVectorClock ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticDomainSyntax ArithmeticFactTransport.
Module ArithmeticGuardedHeadStripPath.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticGuardedHeadStripSyntax.ArithmeticGuardedHeadStripSyntax ArithmeticGuardedHeadStripRows.ArithmeticGuardedHeadStripRows.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation dev:=ArithmeticWorkerBodyParallelProgram.pass. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Definition after (p:nat->term) n x c s:=Or (dev (p 2)(p 3)n s x)(BEx (p 2)(And
 (weak (shift_term(p 8))(shift_term(p 9))(shift_term n)(shift_term x)(shift_term c)(Var 0))
 (dev (shift_term(p 2))(shift_term(p 3))(shift_term n)(shift_term s)(Var 0)))).
Definition local G (p:nat->term):=forall n t c s x,derives G (Le n(p 0))->derives G (Le t(p 0))->derives G (Le c(p 0))->derives G (Le s(p 0))->
 derives G (weak (p 6)(p 7)n t c s)->derives G (dev (p 2)(p 3)n t x)->derives G (after p n x c s).
Definition uniform G p:=forall J f,mv G J f->local J (ren f p).
Lemma local_ext G p q (E:forall i,p i=q i):local G p->local G q.
Proof. unfold local,after;rewrite (E 0),(E 2),(E 3),(E 6),(E 7),(E 8),(E 9);trivial. Qed.
Definition moved G p J f (m:mv G J f)(one:uniform G p):uniform J (ren f p).
Proof. intros K g mg;eapply local_ext;[intro i;symmetry;apply rename_term_comp|exact (one K _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mg))]. Qed.
Local Abbreviation pred p:=(ArithmeticFusedSymbolicVectorClock.predicate 4 (box p) template p).
Lemma pred_ren p f:rename_formula (lift_rename f)(pred p)=pred(ren f p).
Proof. unfold ArithmeticFusedSymbolicVectorClock.predicate;rewrite ArithmeticFusedSymbolicVectorClock.row_ren,ArithmeticFormulaActions.rename_shift;
 apply ArithmeticFusedSymbolicVectorClock.row_ext;intro j;apply ArithmeticFormulaActions.rename_shift. Qed.
Local Abbreviation previous p k:=(before (pred p) k).
Lemma prev_ren p k f:rename_formula f (previous p k)=previous (ren f p)(rn f k).
Proof. rewrite ArithmeticInductionSyntax.before_rename,pred_ren;reflexivity. Qed.
Definition recurse G p n t k u x i (ih:derives G (previous p k))(price:derives G (Le (Succ i)k))
 (h:derives G (hp (p 0)(p 1)n t i u))(d:derives G (dev (p 2)(p 3)n t x)):derives G (result p n u x i).
Proof. pose proof (ArithmeticPrefixRules.use_row G _ k i ih price) as row;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in row;exact (use _ _ _ _ _ _ _ row h d). Qed.
Definition step G p n t k u x i s c (M:derives G (tables p))(one:uniform G p)(ih:derives G (previous p k))
 (h:derives G (hp (p 0)(p 1)n t k u))(d:derives G (dev (p 2)(p 3)n t x))(eq0:derives G (Eq k (Succ i)))
 (tail:derives G (hp (p 0)(p 1)n s i u))(st:derives G (weak (p 6)(p 7)n t c s))(bc:derives G (Le c(p 0))):derives G (result p n u x k).
Proof.
 assert (price:derives G (Le (Succ i)k)) by (eapply right_equality;[apply symmetry;exact eq0|apply reflexive]).
 assert (same:forall j,ren (fun i:nat=>i) p j=p j) by (intro j;apply ArithmeticClauseRenaming.term_identity).
 pose (local0:=local_ext G _ p same (one G _ (fun F d=>eq_rect _ (derives G) d _ (eq_sym (ArithmeticInductionSyntax.rename_identity F))))).
 assert (q:derives G (after p n x c s)).
 { apply (local0 n t c s x);[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 0 h)|apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 1 h)|exact bc|
 apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 1 tail)|exact st|exact d]. }
 eapply or_elim;[exact q| |].
 - eapply weaken;[apply under;exact h|apply ArithmeticCallBounds.forget_successor,under;exact price|].
   eapply recurse;[apply under;exact ih|apply under;exact price|apply under;exact tail|apply here].
 - eapply ex_elim;[apply here|];unfold shift_formula;rewrite result_ren.
   match goal with |-derives (?A::?J) _=>pose (r:=and_right _ _ _ (here J A));assert (m:mv G (A::J) S) by (intros F h0;apply under;apply renaming;apply under;exact h0) end.
   pose proof (m _ M) as m0;rewrite tables_ren in m0. pose proof (m _ h) as h0;rewrite ArithmeticHeadPathProgram.fact_rename in h0.
   pose proof (m _ d) as d0;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in d0.
   pose proof (m _ ih) as ii;rewrite prev_ren in ii. pose proof (m _ tail) as th;rewrite ArithmeticHeadPathProgram.fact_rename in th.
   eapply (prepend _ (ren S p) _ _ _ _ _ (rn S i)(Var 0)(rn S c) m0 h0 d0 (m _ bc)(m _ price)(and_left _ _ _ r)).
   eapply recurse;[exact ii|exact (m _ price)|exact th|exact (and_right _ _ _ r)].
Qed.
Definition dispatch G p n t k u x (M:derives G (tables p))(one:uniform G p)(ih:derives G (previous p k))
 (h:derives G (hp (p 0)(p 1)n t k u))(d:derives G (dev (p 2)(p 3)n t x)):derives G (result p n u x k).
Proof.
 eapply or_elim;[exact (ArithmeticHeadPathFront.front _ _ _ _ _ _ _ _ _ (and_left _ _ _ M) h)| |].
 - eapply restore;[apply under;exact M|apply under;exact h|apply under;exact d|eapply and_right;apply here].
 - eapply (ArithmeticBoundedQuantifierBlocks.eliminate 3);[|apply here];unfold ArithmeticQuantifierBlocks.raise;rewrite result_ren.
   match goal with |-derives (?A::?J) _=>pose (point:=here J A);pose (f:=fun i=>3+i);
   assert (m:mv G (A::J) f) by (intros F h0;apply under,ArithmeticBoundedQuantifierBlocks.push,under;exact h0) end.
   eapply (step _ (ren f p) (rn f n)(rn f t)(rn f k)(rn f u)(rn f x)(Var 0)(Var 2)(Var 1));[rewrite <-tables_ren;apply m;exact M|exact (moved _ _ _ _ m one)|rewrite <-prev_ren;apply m;exact ih|
   pose proof (m _ h) as hh;rewrite ArithmeticHeadPathProgram.fact_rename in hh;exact hh|pose proof (m _ d) as dd;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in dd;exact dd|
   eapply and_left;exact point|eapply and_left;eapply and_right;exact point|do 2 eapply and_right;exact point|].
   apply under,ArithmeticClauseAssignments.variable_bound;lia.
Qed.
Theorem through_path G p n t k u x (M:derives G (tables p))(one:uniform G p)(h:derives G (hp (p 0)(p 1)n t k u))(d:derives G (dev (p 2)(p 3)n t x)):derives G (result p n u x k).
Proof.
 assert (all:derives G (All(pred p))).
 { apply ArithmeticStrongInduction.course_of_values;[apply ArithmeticFusedSymbolicVectorClock.bounded_row,bounded_template|].
   apply all_intro,imp_intro;match goal with |-derives (?F::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G F);assert (ih:derives (F::K)(previous (ren S p)(Var 0))) by (replace (previous (ren S p)(Var 0)) with F;[apply here|unfold past,ArithmeticInductionSyntax.insert;rewrite pred_ren;reflexivity]) end.
   apply ArithmeticFusedSymbolicVectorClock.intro;intros J g v mg fit0 clock;rewrite value;apply imp_intro,imp_intro.
   match type of mg with mv ?K _ g=>match goal with |-derives ?D _=>assert (l:mv K D g) by (intros F pr;apply under,under,mg;exact pr) end end.
   pose proof (l _ ih) as prev0;rewrite prev_ren in prev0.
   match goal with |-derives ?D _=>assert (ix:derives D (previous (ren g(ren S p))(v 0))) end.
   { eapply ArithmeticPrefixRules.restrict;[exact prev0|eapply right_equality;[apply under,under;exact clock|apply reflexive]]. }
   eapply dispatch;[rewrite <-tables_ren,<-tables_ren;apply l,m;exact M| |exact ix|apply under,here|apply here].
   exact (moved _ _ _ _ l (moved _ _ _ _ m one)). }
 pose proof (all_elim G _ k all) as ready;rewrite ArithmeticFusedSymbolicVectorClock.inst_row in ready;exact (use _ _ _ _ _ _ _ ready h d).
Qed.
End ArithmeticGuardedHeadStripPath.
Print Assumptions ArithmeticGuardedHeadStripPath.through_path.
