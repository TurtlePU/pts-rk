(** Bounded descent along an actual stored greedy history. The local rule
    only receives a pass between adjacent digits and the invariant on its
    input at the successor rank. The same label and its origin may be
    quantified together in the invariant. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks
 ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant
 ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelProgram.
Module ArithmeticRankedHistoryDescent.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticRankedOccurrenceInduction.ArithmeticRankedOccurrenceInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation path:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
(** Slots 0--5 record history carrier, pass table, depth, history code,
    length and endpoint. Higher slots belong to the chosen invariant. *)
Definition current A (p:fs) i t:=test A p i (p 2) t Zero (p 8) Zero.
Definition digit (p:fs) i t:=digitF (p 3) (Succ (p 0)) i t.
Definition cfg (p:fs):=ArithmeticParallelHistoryInvariantSyntax.Config (p 0) (p 1) (p 2) (p 3) (p 4) (p 5) (ArithmeticParallelHistoryInvariantSyntax.Pinned (p 5)).
Definition point A (p:fs) i t:=Imp (Le i (p 4)) (Imp (digit p i t) (Imp (current A p i t) (current A p Zero (p 5)))).
Definition level A (p:fs) i:=alls 1 (Exp (Succ (p 0))) (point A (ren S p) (shift_term i) (Var 0)).
Definition property A (p:fs):=level A (ren S p) (Var 0).
Lemma current_ext A p q i t (F:forall j,p j=q j):current A p i t=current A q i t.
Proof. unfold current;rewrite (F 2),(F 8);apply test_ext,F. Qed.
Lemma current_ren A p i t f:rename_formula f (current A p i t)=current A (ren f p) (rn f i) (rn f t).
Proof. unfold current;rewrite test_rename;reflexivity. Qed.
Lemma current_sub A p i t f:subst_formula f (current A p i t)=current A (sub f p) (subst_term f i) (subst_term f t).
Proof. unfold current;rewrite test_subst;reflexivity. Qed.
Lemma point_ext A p q i t (F:forall j,p j=q j):point A p i t=point A q i t.
Proof. unfold point,digit;rewrite (F 4),(F 3),(F 0),(F 5),!(current_ext A p q _ _ F);reflexivity. Qed.
Lemma point_ren A p i t f:rename_formula f (point A p i t)=point A (ren f p) (rn f i) (rn f t).
Proof. unfold point,digit;cbn [rename_formula];rewrite bounded_digit_rename,!current_ren;reflexivity. Qed.
Lemma point_sub A p i t f:subst_formula f (point A p i t)=point A (sub f p) (subst_term f i) (subst_term f t).
Proof. unfold point,digit;cbn [subst_formula];rewrite bounded_digit_subst,!current_sub;reflexivity. Qed.
Lemma level_ext A p q i (F:forall j,p j=q j):level A p i=level A q i.
Proof. unfold level;rewrite (F 0);f_equal;apply point_ext;intro j;unfold ren;rewrite F;reflexivity. Qed.
Lemma level_ren A p i f:rename_formula f (level A p i)=level A (ren f p) (rn f i).
Proof. unfold level;rewrite all_block_rename,point_ren,rename_shift;f_equal;apply point_ext;intro j;apply rename_shift. Qed.
Lemma level_sub A p i f:subst_formula f (level A p i)=level A (sub f p) (subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,ArithmeticDigitSubstitution.lift_shift;f_equal;apply point_ext;intro j;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma inst_level A p i:inst i (property A p)=level A p i.
Proof. unfold inst,property;rewrite level_sub;apply level_ext;intro j;apply instantiate_shift_term. Qed.
Lemma next_level A p:subst_formula next_subst (property A p)=level A (ren S p) (Succ (Var 0)).
Proof. unfold property;rewrite level_sub;apply level_ext;intro j;apply ArithmeticOrderDeductions.next_shift. Qed.
Lemma level_bounded A p i:bounded (level A p i).
Proof. apply alls_bounded;unfold point,digit,current;repeat first [apply bounded_imp|apply digit_bounded|apply test_bounded|constructor]. Qed.
Definition use G A p i t (H:derives G (level A p i)) (L:derives G (Le i (p 4))) (D:derives G (digit p i t))
 (T:derives G (current A p i t)):derives G (current A p Zero (p 5)).
Proof. pose (s:=fun _:nat=>t);pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ s ltac:(intros j hj;exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)) H) as e.
 rewrite point_sub in e;change (shift_term i) with (up 1 i) in e;rewrite (ArithmeticLocalAssignments.assign_up 1 s i) in e.
 rewrite (point_ext A _ p _ _ (fun j=>ArithmeticLocalAssignments.assign_up 1 s (p j))) in e.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ e L) D) T).
Defined.
Definition build G A p i
 (go:forall J f,ext G J f->forall t,derives J (Le (rn f i) (rn f (p 4)))->derives J (digit (ren f p) (rn f i) t)->
 derives J (current A (ren f p) (rn f i) t)->derives J (current A (ren f p) Zero (rn f (p 5)))):derives G (level A p i).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro;eapply (go _ S _ (Var 0));[do 2 apply under;apply here|apply under,here|apply here].
 Unshelve. intros B b;do 3 apply under;exact (push 1 _ G _ b). Defined.
Definition change G A p i t u (E:derives G (Eq t u)) (T:derives G (current A p i t)):derives G (current A p i u).
Proof. pose proof (eq_subst G t u (current A (ren S p) (shift_term i) (Var 0))) as q;unfold inst in q;rewrite !current_sub,!instantiate_shift_term in q.
 rewrite (current_ext A (sub (replace_zero t) (ren S p)) p i _ (fun j=>instantiate_shift_term t (p j))),(current_ext A (sub (replace_zero u) (ren S p)) p i _ (fun j=>instantiate_shift_term u (p j))) in q;exact (q E T). Defined.
Definition rule G A (p:fs):=forall J f,ext G J f->forall k x y,derives J (Le (Succ k) (rn f (p 4)))->
 derives J (digit (ren f p) (Succ k) x)->derives J (digit (ren f p) k y)->derives J (pass (rn f (p 0)) (rn f (p 1)) (rn f (p 2)) x y)->
 derives J (current A (ren f p) (Succ k) x)->derives J (current A (ren f p) k y).
Definition rule_up G A p K f (m:ext G K f) (R:rule G A p):rule K A (ren f p).
Proof. intros J h w k x y b l j v c;assert (q:forall z,ren h (ren f p) z=ren (fun i=>h(f i)) p z) by (intro z;apply rename_term_comp).
 rewrite (current_ext A _ _ (Succ k) x q) in c;rewrite (current_ext A _ _ k y q);eapply (R J (fun i=>h(f i)) (ArithmeticRankedOccurrenceInduction.compose _ _ _ _ _ m w) k x y);
 [rewrite <-(rename_term_comp (p 4) h f);exact b|unfold digit,ren;rewrite <-(rename_term_comp (p 3) h f),<-(rename_term_comp (p 0) h f);exact l|unfold digit,ren;rewrite <-(rename_term_comp (p 3) h f),<-(rename_term_comp (p 0) h f);exact j|rewrite <-(rename_term_comp (p 0) h f),<-(rename_term_comp (p 1) h f),<-(rename_term_comp (p 2) h f);exact v|exact c]. Defined.
Definition advance G A p i (R:rule G A p) (H:derives G (level A p i)) (Rows:derives G (ArithmeticNormalHistorySyntax.rows (p 0) (p 1) (p 2) (p 3) (p 4))):derives G (level A p (Succ i)).
Proof. apply build;intros J f m x paid dx sx;pose (q:=ren f p).
 pose proof (m _ Rows) as rr;rewrite ArithmeticNormalHistorySyntax.rows_rename in rr;pose proof (m _ H) as ih;rewrite level_ren in ih.
 eapply (ArithmeticParallelHistoryInvariant.open_previous _ (cfg q) (rn f i) x);[exact paid|exact rr|exact dx|].
 intros K h w y dy e;rewrite current_ren;pose proof (w _ ih) as hh;rewrite level_ren in hh.
 pose proof (w _ dx) as xx;unfold digit in xx;rewrite bounded_digit_rename in xx.
 pose proof (w _ sx) as ss;rewrite current_ren in ss;eapply (use _ A (ren h q) (rn h (rn f i)) y);[exact hh|apply ArithmeticCallBounds.forget_successor;exact (w _ paid)|exact dy|].
 exact (rule_up _ A p _ f m R K h w (rn h (rn f i)) (rn h x) y (w _ paid) xx dy e ss).
Defined.
Theorem descend G A p x (R:rule G A p) (H:derives G (path (p 0) (p 1) (p 2) x (p 5) (p 4) (p 3)))
 (T:derives G (current A p (p 4) x)):derives G (current A p Zero (p 5)).
Proof. assert (all:derives G (All (property A p))).
 { apply induct;[apply level_bounded|rewrite inst_level;apply build;intros J f m t l d v|rewrite next_level;apply all_intro,imp_intro].
   - eapply change;[|exact v];eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact d|].
     pose proof (m _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H)) as e;rewrite bounded_digit_rename in e;exact e.
   - match goal with |-derives (?C::?F) _=>pose (m:=ArithmeticSourceModelWitnesses.under_binder G C) end.
     eapply advance;[exact (rule_up _ A p _ S m R)|apply here|].
     pose proof (m _ (ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ H)) as rr;rewrite ArithmeticNormalHistorySyntax.rows_rename in rr;exact rr. }
 pose proof (all_elim G _ (p 4) all) as q;rewrite inst_level in q;eapply use;[exact q|apply reflexive|exact (ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ H)|exact T].
Qed.
End ArithmeticRankedHistoryDescent.
Print Assumptions ArithmeticRankedHistoryDescent.descend.
