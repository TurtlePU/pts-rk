(** A binary constructor can be followed across the full parent and child
    histories, including a stop strictly before their final observations. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionRules ArithmeticReadbackParallelHistorySyntax.
Module ArithmeticReadbackParallelHistories.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelHistorySyntax.ArithmeticReadbackParallelHistorySyntax.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Definition config p mode c:=ArithmeticParallelHistoryInvariantSyntax.Config (p (ix c)) (p (3+ix c)) (depth p mode c) (p (8+ix c)) (p 7) (p (15+ix c)) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Definition previous G p mode c i x Z (H:derives G (run p mode c)) (B:derives G (Le (Succ i) (p 7))) (X:derives G (dig c p (Succ i) x))
 (go:forall K f,mv G K f->forall u,derives K (dig c (ren f p) (rename_term f i) u)->derives K (step (ren f p) mode c (rename_term f x) u)->derives K (rename_formula f Z)):derives G Z.
Proof. eapply (ArithmeticParallelHistoryInvariant.open_previous G (config p mode c) i x);[exact B|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H|exact X|].
 intros K f m u d h;eapply (go K f m u);[exact d|];unfold step,config,ArithmeticParallelHistoryInvariantSyntax.ren,ArithmeticParallelHistoryInvariantSyntax.maps,ArithmeticParallelHistoryInvariantSyntax.accepted in *;cbn in h;destruct c;cbn [depth] in *;rewrite ?next_rename in h;exact h.
Defined.
Definition shape mode v:=Eq (v whole) (binary (tag mode) (v left) (v right)).
Definition map3 f (v:component->term) c:=rename_term f (v c).
Lemma shape_rename mode v f:rename_formula f (shape mode v)=shape mode (map3 f v). Proof. unfold shape;cbn [rename_formula];rewrite binary_rename;reflexivity. Qed.
Definition at_digit G p i (v:component->term):=forall c,derives G (dig c p i (v c)).
Definition ending G p:=at_digit G p (p 11) (fun c=>p(12+ix c)).
Definition runs G p mode:=forall c,derives G (run p mode c).
Definition advance G p mode:=forall K f,mv G K f->forall i a b,
 derives K (Le (Succ i) (rename_term f (p 7)))->at_digit K (ren f p) i b->
 derives K (shape mode a)->(forall c,derives K (step (ren f p) mode c (a c) (b c)))->derives K (shape mode b).
Lemma ren_comp p f g i:ren g (ren f p) i=ren (fun j=>g(f j)) p i. Proof. unfold ren;apply rename_term_comp. Qed.
Definition lift_advance G K f (m:mv G K f) p mode (A:advance G p mode):advance K (ren f p) mode.
Proof. intros J g h i a b l d e t;apply (A J (fun j=>g(f j)) (ArithmeticSuperdevelopmentSubstitutionRules.compose G K J f g m h) i a b).
 - unfold ren in l;rewrite rename_term_comp in l;exact l.
 - intro c;specialize (d c);unfold dig,ren in d;rewrite !rename_term_comp in d;exact d.
 - exact e.
 - intro c;specialize (t c);unfold step,depth,ren in t;destruct c;rewrite !rename_term_comp in t;exact t.
Defined.
Definition lift_runs G K f (m:mv G K f) p mode (H:runs G p mode):runs K (ren f p) mode.
Proof. intro c;pose proof (m _ (H c)) as E;rewrite run_rename in E;exact E. Defined.
Definition lift_dig G K f (m:mv G K f) p i a (H:at_digit G p i a):at_digit K (ren f p) (rename_term f i) (map3 f a).
Proof. intro c;pose proof (m _ (H c)) as E;rewrite dig_rename in E;exact E. Defined.
Definition lift_ending G K f (m:mv G K f) p (H:ending G p):ending K (ren f p).
Proof. exact (lift_dig G K f m p _ _ H). Defined.
Definition pack (z x y:term) c:=match c with whole=>z|left=>x|right=>y end.
Definition next_all G p mode i a Z (H:runs G p mode) (L:derives G (Le (Succ i) (p 7))) (D:at_digit G p (Succ i) a)
 (go:forall K f,mv G K f->forall b,at_digit K (ren f p) (rename_term f i) b->(forall c,derives K (step (ren f p) mode c (rename_term f (a c)) (b c)))->derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply (previous G p mode whole i (a whole));[apply H|exact L|apply D|].
 intros K f m z dz hz;pose (p1:=ren f p);pose (i1:=rename_term f i).
 pose proof (lift_runs G K f m p mode H) as h1;pose proof (lift_dig G K f m p _ a D) as d1.
 eapply (previous K p1 mode left i1 (rename_term f (a left)));[apply h1|exact (m _ L)|apply d1|].
 intros J g s x dx hx;pose (p2:=ren g p1);pose (i2:=rename_term g i1).
 pose proof (lift_runs K J g s p1 mode h1) as h2;pose proof (lift_dig K J g s p1 _ _ d1) as d2.
 eapply (previous J p2 mode right i2 (rename_term g (rename_term f (a right))));[apply h2|exact (s _ (m _ L))|apply d2|].
 intros K' h v y dy hy;rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 pose (tr:=fun j=>h(g(f j)));pose (allmoves:=ArithmeticSuperdevelopmentSubstitutionRules.compose G J K' (fun j=>g(f j)) h (ArithmeticSuperdevelopmentSubstitutionRules.compose G K J f g m s) v).
 eapply (go K' tr allmoves (pack (rename_term (fun j=>h(g j)) z) (rename_term h x) y));intro c;destruct c;unfold pack.
 - pose proof (v _ (s _ dz)) as E;rewrite !dig_rename in E;unfold dig,ren in *;rewrite !rename_term_comp in E;exact E.
 - pose proof (v _ dx) as E;rewrite dig_rename in E;unfold dig,p1,i1,ren in *;rewrite !rename_term_comp in E;exact E.
 - unfold dig,p2,p1,i2,i1,ren in dy;rewrite !rename_term_comp in dy;exact dy.
 - pose proof (v _ (s _ hz)) as E;rewrite !step_rename in E;unfold step,depth,ren in *;rewrite !rename_term_comp in E;exact E.
 - pose proof (v _ hx) as E;rewrite step_rename in E;unfold step,depth,p1,ren in *;rewrite !rename_term_comp in E;exact E.
 - unfold step,depth,p2,p1,ren in hy;rewrite ?next_rename,!rename_term_comp in hy;exact hy.
Defined.
Definition shift_index G p c i j x (E:derives G (Eq i j)) (D:derives G (dig c p i x)):derives G (dig c p j x).
Proof. pose proof (eq_subst G i j (dig c (ren S p) (Var 0) (shift_term x))) as H;unfold dig,inst in H;rewrite !bounded_digit_subst in H;cbn [subst_term replace_zero] in H;unfold ren in H;rewrite !instantiate_shift_term in H;exact (H E D). Defined.
Definition at_goal G p mode i a (D:at_digit G p i a) (E:ending G p) (J:derives G (Eq (p 11) i)) (V:derives G (shape mode a)):derives G (goal p mode).
Proof.
 assert (same:forall c,derives G (Eq (p (12+ix c)) (a c))).
 { intro c;eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact (shift_index G p c (p 11) i _ J (E c))|apply D]. }
 eapply transitivity;[exact (same whole)|eapply transitivity;[exact V|apply binary_equal;apply symmetry;[exact (same left)|exact (same right)]]].
Defined.
Definition level_intro G p mode i
 (go:forall K f,mv G K f->forall a,derives K (Le (rename_term f (p 11)) (rename_term f i))->derives K (Le (rename_term f i) (rename_term f (p 7)))->at_digit K (ren f p) (rename_term f i) a->derives K (shape mode a)->derives K (goal (ren f p) mode)):derives G (level p mode i).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 eapply (go _ (fun j=>3+j) (ArithmeticFusedZeroFrameWitnesses.raised 3 (box p) G _) (pack (Var 2) (Var 1) (Var 0))).
 all: match goal with |-derives (?A::?K) _=>pose proof (here K A) as V| |-at_digit (?A::?K) _ _ _=>pose proof (here K A) as V end.
 - exact (and_left _ _ _ V).
 - exact (and_left _ _ _ (and_right _ _ _ V)).
 - intros [];[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ V)))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ V))))|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ V))))) ].
 - exact (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ V))))).
Defined.
Definition next G p mode i (H:runs G p mode) (End:ending G p) (A:advance G p mode) (I:derives G (level p mode i)):derives G (level p mode (Succ i)).
Proof.
 apply level_intro;intros K f m a j l d eqv.
 pose (q:=ren f p);pose (i1:=rename_term f i).
 eapply or_elim;[exact (forward _ _ _ (arithmetic _ _ (order_successor _ _)) j)| |].
 - match goal with |-derives (?P::K) _=>assert (mv1:mv G (P::K) f) by (intros T t;apply under;exact (m _ t)) end.
   eapply (next_all _ q mode i1 a);[exact (lift_runs _ _ _ mv1 _ _ H)|apply under;exact l|intro c;apply under;apply d|].
   intros J g h b ds st;rewrite goal_rename.
   pose (p2:=ren g q);pose (i2:=rename_term g i1).
   eapply (use J p2 mode i2 (b whole) (b left) (b right)).
   + pose proof (h _ (mv1 _ I)) as L;rewrite !level_rename in L;exact L.
   + apply and_intro;[exact (h (Le (q 11) i1) (here _ _))|apply and_intro;[apply ArithmeticCallBounds.forget_successor;exact (h _ (under _ _ _ l))|]].
     repeat apply and_intro;first [apply ds|eapply (lift_advance G _ f mv1 p mode A J g h i2 (map3 g a) b);[exact (h _ (under _ _ _ l))|exact ds|pose proof (h _ (under _ _ _ eqv)) as Y;rewrite shape_rename in Y;exact Y|exact st]].
 - eapply at_goal;[intro c;apply under;apply d|intro c;apply under;exact (lift_ending G K f m p End c)|apply here|apply under;exact eqv].
Defined.
Theorem at_digit_shape G p mode (H:runs G p mode) (End:ending G p) (A:advance G p mode)
 (L:derives G (Le (p 11) (p 7))) (E:derives G (shape mode (fun c=>p(18+ix c)))):derives G (goal p mode).
Proof.
 assert (P:derives G (All (pred p mode))).
 { apply induct;[apply level_bounded|rewrite pred_inst;apply level_intro;intros K f m a j l d eqv;eapply at_goal;[exact d|exact (lift_ending G K f m p End)|eapply forward;[apply arithmetic,order_zero|exact j]|exact eqv]|].
   rewrite pred_next;apply all_intro,imp_intro;match goal with |-derives ?K _=>assert (mov:mv G K S) by (intros T t;apply under,renaming;exact t) end.
   eapply next;[exact (lift_runs _ _ _ mov _ _ H)|exact (lift_ending _ _ _ mov _ End)|exact (lift_advance _ _ _ mov _ _ A)|apply here]. }
 pose proof (all_elim G _ (p 7) P) as I;rewrite pred_inst in I.
 eapply (use G p mode (p 7) (p 18) (p 19) (p 20) I);apply and_intro;[exact L|apply and_intro;[apply reflexive|]].
 apply and_intro;[eapply ArithmeticNormalHistorySyntax.last;exact (H whole)|apply and_intro;[eapply ArithmeticNormalHistorySyntax.last;exact (H left)|apply and_intro;[eapply ArithmeticNormalHistorySyntax.last;exact (H right)|exact E]]].
Qed.
End ArithmeticReadbackParallelHistories.
Print Assumptions ArithmeticReadbackParallelHistories.at_digit_shape.
