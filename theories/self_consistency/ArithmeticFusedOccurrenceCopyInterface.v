(** A bounded interface for an individual lambda occurrence at a given
    pair of original classifier grades. It can change rank observers.
    Passing through a reducer consumes the actual child edge and stores
    its returned body reading. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankedOccurrenceInduction ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticFusedZeroApplication
 ArithmeticLambdaGradeDecoration ArithmeticSelectedLambdaComparison ArithmeticOccurrenceRouteAlternatives ArithmeticFusedOccurrenceCopySweepCode
 ArithmeticFusedOccurrenceCopySweepChain ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyInterface.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation lam:=(binary TLam).
Local Abbreviation rk:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation side:=ArithmeticFusedOccurrenceCopySweepCode.side.
Local Abbreviation model:=ArithmeticRankedRedexCases.model_at. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry.
Local Abbreviation kel:=ArithmeticFusedOccurrenceCopySweepCode.language. Local Abbreviation opts:=ArithmeticFusedOccurrenceCopySweepCode.options.
Local Abbreviation keeps:=ArithmeticFusedOccurrenceCopySweepCode.keeps. Local Abbreviation both:=ArithmeticFusedOccurrenceCopySweepCode.both.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation label:=ArithmeticLambdaGradeDecoration.marked.
Definition language:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>7)(fun _ (p:fs) t l n i j s=>side (p 0)(p 1)n t l i j s 0) _ _ _ _).
 - intros b p q t l n i j s v E H;unfold side;cbn [Nat.add];rewrite (E 0),(E 1);do 7 (match goal with |-context[s ?i]=>rewrite (H i) by lia end);reflexivity.
 - intros;apply ArithmeticFusedOccurrenceCopySweepChain.side_ren.
 - intros;unfold side,bind;cbn [subst_formula];rewrite ArithmeticContextInsertionSyntax.binary_subst,
   !ArithmeticCallSyntax.pair_subst,ArithmeticRankedRedexProgram.fact_subst;reflexivity.
 - intros;unfold side;repeat first[apply bounded_eq|apply ArithmeticCheckerFacts.fact_bounded|apply bounded_and].
Defined.
Definition reading (p:fs)n t l i j:=ArithmeticOccurrenceRouteAlternatives.branch language true p t l n i j.
Lemma reading_ext p q n t l i j (E:forall k,p k=q k):reading p n t l i j=reading q n t l i j.
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_ext;exact E. Qed.
Lemma reading_ren p n t l i j f:rename_formula f(reading p n t l i j)=reading(ren f p)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j).
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_ren. Qed.
Lemma reading_sub p n t l i j f:subst_formula f(reading p n t l i j)=reading(sub f p)(st f n)(st f t)(st f l)(st f i)(st f j).
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_sub. Qed.
Lemma reading_bounded p n t l i j:bounded(reading p n t l i j).
Proof. apply ArithmeticOccurrenceRouteAlternatives.branch_bounded. Qed.
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Definition pack G p n t l i j s k (B:forall x,x<7->derives G(Le(s(x+k))(p 0)))(H:derives G(side(p 0)(p 1)n t l i j s k)):
 derives G(reading p n t l i j).
Proof.
 pose (d:=ArithmeticOccurrenceRouteAlternatives.pack language G true p t l n i j (fun x=>s(x+k)) B H).
 eapply or_elim;[exact d|apply here|apply here].
Qed.
Definition change G p n t l i j i' j' s k (I:derives G(Eq i i'))(J:derives G(Eq j j'))
 (H:derives G(side(p 0)(p 1)n t l i j s k)):derives G(side(p 0)(p 1)n t l i' j' s k).
Proof.
 apply and_intro;[get H|apply and_intro];[eapply transitivity;[get H|apply ArithmeticCallCongruence.pair_equal;[apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact I]|apply eq_reflexivity]]|].
 eapply ArithmeticFactTransport.transport;[|do 2 eapply and_right;exact H];repeat first[split|apply eq_reflexivity|exact tt|exact J].
Qed.
Definition from_rows G p cap n t l g hf A b al bl i j ag ah bh
 (raw:derives G(Eq t(lam A b)))(mark:derives G(Eq l(bind g i al bl)))
 (root:derives G(ent p cap n t l g hf))(annotation:derives G(ent p cap n A al ag ah))(body:derives G(ent p cap (Succ n)b bl j bh)):
 derives G(reading p n t l i j).
Proof.
 pose (w:=fun k=>nth k [A;b;g;al;bl;cap;bh] Zero).
 pose (rt:=fun r=>ArithmeticRankedCompactRows.field G p _ _ _ _ _ _ r root).
 pose (ax:=fun r=>ArithmeticRankedCompactRows.field G p _ _ _ _ _ _ r annotation).
 pose (bx:=fun r=>ArithmeticRankedCompactRows.field G p _ _ _ _ _ _ r body).
 eapply (pack G p n t l i j w 0).
 - intros k H;rewrite Nat.add_0_r;do 7 (destruct k as [|k];[first[apply (ax 2)|apply (bx 2)|apply (rt 4)|apply (ax 3)|apply (bx 3)|apply (rt 0)|apply (bx 5)]|]);lia.
 - apply and_intro;[exact raw|apply and_intro;[exact mark|exact body]].
Qed.
Theorem original G X n D A b cv i j l h r z (L:derives G(label X n D A b cv i j l h r z)):
 derives G(reading (src X)n (lam A b)(bind cv i l r)i j).
Proof.
 eapply (from_rows G (src X) Zero n (lam A b)(bind cv i l r) cv (Succ Zero) A b l r i j Zero h z);[apply eq_reflexivity|apply eq_reflexivity| | |].
 - eapply and_left;eapply and_right;do 2 eapply and_left;exact L.
 - eapply and_left;eapply and_right;do 2 eapply and_left;eapply and_right;exact L.
 - eapply and_left;eapply and_right;eapply and_left;do 2 eapply and_right;exact L.
Qed.
Theorem sweep G p q n m t l u a i j (P:derives G(model p))(Q:derives G(models q))
 (old:derives G(reading p n t l i j))(pass:derives G(keeps q m t l u a)):derives G(reading(pars q)m u a i j).
Proof.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch language _ true p t l n i j);[exact old|].
 intros K f s mv bounds data;rewrite reading_ren.
 pose proof (mv _ pass) as step;rewrite ArithmeticFusedOccurrenceCopySweepCode.keeps_ren in step.
 pose (start:=imp_elim _ _ _ step (ArithmeticFusedZeroApplication.lambda_at K _ _ _ (symmetry _ _ _ (and_left _ _ _ data)))).
 pose (P0:=ArithmeticRankedOccurrenceInduction.lift_model G p K f mv P).
 pose proof (mv _ Q) as qq;rewrite ArithmeticUniformStampObservers.models_ren in qq.
 eapply (ArithmeticOccurrenceRouteAlternatives.open_branch kel K true (opts(ren f q))(rn f t)(rn f l)(rn f m)(rn f u)(rn f a));[exact start|].
 intros K' g r mv' bounds' steps;rewrite reading_ren.
 pose proof (mv' _ data) as oldrow;change (derives K'(rename_formula g(side ((ren f p)0)((ren f p)1)(rn f n)(rn f t)(rn f l)(rn f i)(rn f j)s 0))) in oldrow;rewrite ArithmeticFusedOccurrenceCopySweepChain.side_ren in oldrow.
 pose proof (mv' _ qq) as Q0;rewrite ArithmeticUniformStampObservers.models_ren in Q0.
 pose (newp:=pars(ren g(ren f q))).
 pose (same:=ArithmeticFusedOccurrenceCopySweepChain.same_entry K' (ren g(ren f p)) newp _ _ _ _ _ _ _ _ (ren g s)0 r 2
 (ArithmeticRankedOccurrenceInduction.lift_model K (ren f p) K' g mv' P0) ltac:(get Q0) oldrow (and_left _ _ _ steps)).
 eapply (pack K' newp _ _ _ _ _ r 9).
 - intros k H;apply bounds';cbn;lia.
 - eapply change;[apply symmetry;get same|apply symmetry;get same|eapply and_right;exact steps].
Qed.
End ArithmeticFusedOccurrenceCopyInterface.
Print Assumptions ArithmeticFusedOccurrenceCopyInterface.original.
Print Assumptions ArithmeticFusedOccurrenceCopyInterface.sweep.
