(** The remaining beta operation rebuilds an actual observation within the
    next stage's ceiling. Derive the finite-table action used by the terminal
    proof uniformly from the single-step witness operation. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder
 ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticLocalAssignments.
From ManuscriptArithmeticTransport Require Import ObservationGrid ObservationStages BoundedObservation.
From ManuscriptArithmeticTransport Require TraceActions ObserverTable EqualityTransport.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation choose:=TraceActions.choose.
Definition pair_actions L p j e x y:=And (Imp (within (width L p j) x)(within (width L p (Add j e)) y))
 (Imp (within (width L p j) y)(within (width L p (Add j e)) x)).
Definition step L p V H M n e x y j:=Imp (fact H (Succ V) Context [n;e;x;y])
 (Imp (Le (Add j e) M)(pair_actions L p j e x y)).
Definition service L p V H M:=ArithmeticQuantifierBlocks.alls 5
 (step L (map_terms(up 5)p)(up 5 V)(up 5 H)(up 5 M)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0)).
Lemma step_ren L p V H M n e x y j f: rename_formula f(step L p V H M n e x y j)=
 step L (map_terms(rn f)p)(rn f V)(rn f H)(rn f M)(rn f n)(rn f e)(rn f x)(rn f y)(rn f j).
Proof. unfold step,pair_actions;cbn [rename_formula];rewrite fact_rename,!within_ren,!width_ren;reflexivity. Qed.
Lemma step_sub L p V H M n e x y j f: subst_formula f(step L p V H M n e x y j)=
 step L (map_terms(st f)p)(st f V)(st f H)(st f M)(st f n)(st f e)(st f x)(st f y)(st f j).
Proof. unfold step,pair_actions;cbn [subst_formula];rewrite fact_subst,!within_sub,!width_sub;reflexivity. Qed.
Lemma step_ext L p q V H M n e x y j (S:forall i,p i=q i):step L p V H M n e x y j=step L q V H M n e x y j.
Proof. unfold step,pair_actions;rewrite !(width_ext L p q _ S);reflexivity. Qed.
Lemma service_ren L p V H M f:rename_formula f(service L p V H M)=service L (map_terms(rn f)p)(rn f V)(rn f H)(rn f M).
Proof. unfold service;cbn [ArithmeticQuantifierBlocks.alls rename_formula];rewrite step_ren;unfold up;rewrite !rename_term_comp;
 do 5 f_equal;apply step_ext;intro i;unfold map_terms;rewrite !rename_term_comp;reflexivity. Qed.
Lemma access G L p V H M n e x y j b (D:derives G(service L p V H M))
 (S:derives G(fact H (Succ V) Context [n;e;x;y])) (B:derives G(Le (Add j e) M))
 (old:derives G(within (width L p j) (choose b x y))):derives G(within (width L p (Add j e)) (choose b y x)).
Proof.
 pose (v:=fun i=>nth i [j;y;x;e;n] Zero).
 pose proof (TraceActions.all_assigned 5 _ _ v D) as P;rewrite step_sub,!ArithmeticLocalAssignments.assign_up in P.
 rewrite (step_ext L _ p) in P by (intro i;apply ArithmeticLocalAssignments.assign_up).
 pose proof (imp_elim _ _ _ (imp_elim _ _ _ P S) B) as two;
 destruct b;[exact (imp_elim _ _ _ (and_right _ _ _ two) old)|exact (imp_elim _ _ _ (and_left _ _ _ two) old)].
Qed.
Lemma endpoints G V H n e x y b (D:derives G(fact H (Succ V) Context [n;e;x;y])):
 derives G(Le (choose b y x) V).
Proof. destruct b;apply ArithmeticDiscreteOrder.reflects;[exact (field_bound _ _ _ _ _ 2 D)|exact (field_bound _ _ _ _ _ 3 D)]. Qed.
Lemma advance G L p V H M n e x y j b (D:derives G(service L p V H M)) (E:derives G(fact H (Succ V) Context [n;e;x;y]))
 (room:derives G(Le (Add j e) M)) (old:derives G(seen L p j (choose b x y))):
 derives G(seen L p (Add j e) (choose b y x)).
Proof.
 eapply use_seen;[exact old|]. intros J f k mv lim start;rewrite seen_ren;cbn [rn].
 pose proof (mv _ D) as S;rewrite service_ren in S;pose proof (mv _ E) as step0;rewrite fact_rename in step0.
 pose proof (ArithmeticAdditionOrder.left_monotone _ _ _ (rn f e) lim) as paid.
 eapply record;[exact paid|].
 destruct b;[eapply (access _ _ _ _ _ _ _ _ _ _ _ true S step0)|eapply (access _ _ _ _ _ _ _ _ _ _ _ false S step0)];
 [eapply transitive;[exact paid|exact (mv _ room)]|exact start|eapply transitive;[exact paid|exact (mv _ room)]|exact start].
Qed.
Lemma act G L p V H M F n e x y (rep:derives G(represents (observations L) p V M F))
 (svc:derives G(service L p V H M)) (E:derives G(fact H (Succ V) Context [n;e;x;y])):
 derives G(TraceActions.action F M e x y).
Proof.
 apply TraceActions.introduce;intros J f j b mv room old.
 pose proof (mv _ rep) as R;rewrite represents_ren in R.
 pose proof (mv _ svc) as S;rewrite service_ren in S.
 pose proof (mv _ E) as step0;rewrite fact_rename in step0.
 pose proof (ObservationGrid.read _ _ _ _ _ _ _ _ R old) as cell.
 eapply (ObservationGrid.write _ _ _ _ _ _ _ _ R);[exact room|exact (endpoints _ _ _ _ _ _ _ b step0)|].
 exact (advance _ _ _ _ _ _ _ _ _ _ _ b S step0 room (and_right _ _ _ (and_right _ _ _ cell))).
Qed.
Theorem steps G L p V H M F (rep:derives G(represents (observations L) p V M F))
 (svc:derives G(service L p V H M)):derives G(EqualityTransport.steps V H F M).
Proof.
 pose proof (ObserverTable.push 4 _ _ rep) as r;unfold ArithmeticQuantifierBlocks.raise in r;rewrite represents_ren in r.
 pose proof (ObserverTable.push 4 _ _ svc) as s;unfold ArithmeticQuantifierBlocks.raise in s;rewrite service_ren in s.
 apply ObserverTable.close_all,imp_intro;eapply act;[apply under;exact r|apply under;exact s|apply here].
Qed.
Print Assumptions steps.
