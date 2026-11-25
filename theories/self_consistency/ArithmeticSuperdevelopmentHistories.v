(** Propagate an actual superdevelopment across two independent histories of
    the same length. Only the two adjacent literal rows enter each induction
    step. Neither endpoint has to have been identified as normal. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalHistorySyntax ArithmeticNormalHistoryRows ArithmeticNormalHistoryTraversal ArithmeticParallelHistoryInvariantSyntax ArithmeticParallelHistoryInvariant ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionRules ArithmeticSuperdevelopmentHistorySyntax.
Module ArithmeticSuperdevelopmentHistories.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentHistorySyntax.ArithmeticSuperdevelopmentHistorySyntax.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Definition pass_at (r:bool) (p:nat->term) x y:=pass (if r then p 2 else p 0) (if r then p 3 else p 1) (p 4) x y.
Definition advance G (p:nat->term):=forall K f,move G K f->forall i x y X Y,
 derives K (Le (Succ i) (rename_term f (p 5)))->derives K (digit false (ren f p) (Succ i) x)->derives K (digit true (ren f p) (Succ i) y)->
 derives K (edge (ren f p) x y)->derives K (pass_at false (ren f p) x X)->derives K (pass_at true (ren f p) y Y)->derives K (edge (ren f p) X Y).
Definition config (r:bool) (p:nat->term):=ArithmeticParallelHistoryInvariantSyntax.Config (if r then p 2 else p 0) (if r then p 3 else p 1) (p 4) (if r then p 7 else p 6) (p 5) (if r then p 9 else p 8) (ArithmeticParallelHistoryInvariantSyntax.Pinned Zero).
Definition previous G r p x i t Z (H:derives G (chain r p x)) (B:derives G (Le (Succ i) (p 5))) (T:derives G (digit r p (Succ i) t))
 (go:forall K f,move G K f->forall u,derives K (digit r (ren f p) (rename_term f i) u)->derives K (pass_at r (ren f p) (rename_term f t) u)->derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticParallelHistoryInvariant.open_previous G (config r p) i t);[exact B|destruct r;eapply ArithmeticNormalHistorySyntax.trace_rows;exact H|exact T|].
 intros K f mv u D F;eapply (go K f mv u);destruct r;assumption.
Defined.
Lemma ren_point f g p i:ren g (ren f p) i=ren (fun z=>g (f z)) p i.
Proof. unfold ren;apply rename_term_comp. Qed.
Definition advance_move G K f (mv:move G K f) p (A:advance G p):advance K (ren f p).
Proof.
 intros J g j i x y X Y L DX DY D U V.
 unfold digit,edge,pass_at in *;cbn iota in *;rewrite !ren_point in *;unfold ren in L;rewrite rename_term_comp in L.
 pose proof (A J (fun a=>g (f a)) (ArithmeticSuperdevelopmentSubstitutionRules.compose G K J f g mv j) i x y X Y L DX DY D U V) as H;exact H.
Defined.
Definition extend G p a b i x y (A:advance G p) (L:derives G (chain false p a)) (R:derives G (chain true p b))
 (H:derives G (level p i)) (J:derives G (Le (Succ i) (p 5))) (X:derives G (digit false p (Succ i) x)) (Y:derives G (digit true p (Succ i) y)) (E:derives G (edge p x y)):derives G (edge p (p 8) (p 9)).
Proof.
 eapply (previous G false p a i x);[exact L|exact J|exact X|];intros K f m u DU FU;rewrite edge_rename.
 pose proof (m _ R) as RR;rewrite chain_rename in RR.
 pose proof (m _ Y) as YY;rewrite digit_rename in YY.
 eapply (previous K true (ren f p) (rename_term f b) (rename_term f i) (rename_term f y));[exact RR|exact (m _ J)|exact YY|].
 intros P g h v DV FV;rewrite edge_rename.
 pose (p2:=ren g (ren f p)).
 pose (mv:=ArithmeticSuperdevelopmentSubstitutionRules.compose G K P f g m h).
 pose proof (h _ (m _ H)) as IH;rewrite !level_rename in IH.
 pose proof (h _ (m _ J)) as J2;cbn [rename_formula rename_term] in J2.
 pose proof (h _ DU) as U2;rewrite digit_rename in U2.
 eapply (use P p2 _ _ _ IH);[eapply ArithmeticCallBounds.forget_successor;exact J2|exact U2|exact DV|].
 eapply (advance_move G K f m p A P g h (rename_term g (rename_term f i)) (rename_term g (rename_term f x)) (rename_term g (rename_term f y)) (rename_term g u) v).
 - exact J2.
 - pose proof (h _ (m _ X)) as P0;rewrite !digit_rename in P0;exact P0.
 - pose proof (h _ (m _ Y)) as P0;rewrite !digit_rename in P0;exact P0.
 - pose proof (h _ (m _ E)) as P0;rewrite !edge_rename in P0;exact P0.
 - pose proof (h _ FU) as P0;unfold pass_at in P0;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in P0;exact P0.
 - exact FV.
Defined.
Definition level_intro G p i (go:forall K f,move G K f->forall x y,
 derives K (Le (rename_term f i) (rename_term f (p 5)))->derives K (digit false (ren f p) (rename_term f i) x)->derives K (digit true (ren f p) (rename_term f i) y)->
 derives K (edge (ren f p) x y)->derives K (edge (ren f p) (rename_term f (p 8)) (rename_term f (p 9)))):derives G (level p i).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro,imp_intro.
 eapply (go _ (fun i=>2+i));[intros A Q;do 4 apply under;exact (push 2 (box p) G _ Q)|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Defined.
Definition zero G p a b (L:derives G (chain false p a)) (R:derives G (chain true p b)):derives G (level p Zero).
Proof.
 apply level_intro;intros K f mv x y B X Y E.
 pose proof (mv _ L) as LL;rewrite chain_rename in LL;pose proof (mv _ R) as RR;rewrite chain_rename in RR.
 eapply ArithmeticFactTransport.transport;[|exact E];split;[apply eq_reflexivity|split;[|split;[|exact tt]]].
 - eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact X|eapply ArithmeticNormalHistorySyntax.initial;exact LL].
 - eapply ArithmeticNormalHistoryTraversal.digit_unique;[exact Y|eapply ArithmeticNormalHistorySyntax.initial;exact RR].
Defined.
Definition next G p a b i (A:advance G p) (L:derives G (chain false p a)) (R:derives G (chain true p b)) (I:derives G (level p i)):derives G (level p (Succ i)).
Proof. apply level_intro;intros K f mv x y J X Y E.
 pose proof (mv _ L) as LL;rewrite chain_rename in LL;pose proof (mv _ R) as RR;rewrite chain_rename in RR;pose proof (mv _ I) as II;rewrite level_rename in II.
 exact (extend K (ren f p) _ _ _ x y (advance_move G K f mv p A) LL RR II J X Y E).
Defined.
Theorem transport G p a b (A:advance G p) (L:derives G (chain false p a)) (R:derives G (chain true p b)) (E:derives G (edge p a b)):derives G (edge p (p 8) (p 9)).
Proof.
 assert (H:derives G (All (predicate p))).
 {apply induct;[apply level_bounded|rewrite pred_inst;eapply zero;[exact L|exact R]|].
 rewrite pred_next;apply all_intro,imp_intro.
 match goal with |-derives ?K _=>assert (mv:move G K S) by (intros F Q;apply under,renaming;exact Q) end.
 pose proof (mv _ L) as LL;rewrite chain_rename in LL;pose proof (mv _ R) as RR;rewrite chain_rename in RR.
 eapply next;[exact (advance_move _ _ _ mv p A)|exact LL|exact RR|apply here]. }
 pose proof (all_elim G _ (p 5) H) as HH;rewrite pred_inst in HH.
 eapply use;[exact HH|apply reflexive|eapply ArithmeticNormalHistorySyntax.last;exact L|eapply ArithmeticNormalHistorySyntax.last;exact R|exact E].
Qed.
End ArithmeticSuperdevelopmentHistories.
Print Assumptions ArithmeticSuperdevelopmentHistories.transport.
