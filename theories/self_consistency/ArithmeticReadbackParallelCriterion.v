(** The paired induction consequence of an actual readback observation.
    Normal endpoints agree with its value. For an atomic certificate every
    intermediate greedy digit is also required to retain a non-lambda head. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerFacts ArithmeticNormalizedFacts ArithmeticNormalReductionInvariant ArithmeticNormalHistorySyntax ArithmeticNormalHistoryNodeSyntax ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroFrameWitnesses ArithmeticReadbackParallelWorld ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticReadbackParallelCriterion.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticBoundedDigits.ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution.ArithmeticBoundedDigitSubstitution ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticReadbackParallelWorld.ArithmeticReadbackParallelWorld.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation runs:=ArithmeticParallelPassBounds.runs.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
(** Slots 18 through 22 contain the independent normal observer, its
    carrier, its original checker and width, and its own width. *)
Definition fixed (p:nat->term) n y:=ArithmeticNormalReductionInvariant.normal (p 18) (p 22) n y.
Definition viewed (p:nat->term):=ArithmeticNormalizedFacts.model (p 19) (p 20) (p 21) (p 18) (p 22).
Lemma viewed_rename p f:rename_formula f (viewed p)=viewed (ren f p). Proof. apply ArithmeticNormalizedFacts.model_rename. Qed.
Definition digits_bound (p:nat->term):=Add (p 10) (Exp(Succ(runs(p 5)))).
Definition head_at p L i z:=Imp (Le i (p 10)) (Imp (digit p L i z) (Not (lambda z))).
Definition heads p L:=alls 2 (digits_bound p) (head_at (ren (fun j=>2+j) p) (up 2 L) (Var 1) (Var 0)).
Definition result p (normal:bool) n u y L:=And (Imp (fixed p n y) (Eq y u)) (if normal then Eq Zero Zero else heads p L).
Definition validity p normal n t u y L:=Imp (history p n t y L) (result p normal n u y L).
Definition history_bound (p:nat->term):=Add (Exp(Succ(runs(p 5)))) (ArithmeticNormalHistorySyntax.limit (runs(p 5)) (p 10)).
Definition row p normal n t u:=alls 2 (history_bound p) (validity (ren (fun j=>2+j) p) normal (up 2 n) (up 2 t) (up 2 u) (Var 1) (Var 0)).
Lemma fixed_rename p n y f:rename_formula f (fixed p n y)=fixed (ren f p) (rename_term f n) (rename_term f y). Proof. apply ArithmeticNormalReductionInvariant.normal_rename. Qed.
Lemma head_ext p q L i z (E:forall j,p j=q j):head_at p L i z=head_at q L i z. Proof. unfold head_at,digit;rewrite (E 10),(E 5);reflexivity. Qed.
Lemma head_rename p L i z f:rename_formula f (head_at p L i z)=head_at (ren f p) (rename_term f L) (rename_term f i) (rename_term f z). Proof. unfold head_at,Not;cbn [rename_formula];rewrite digit_rename,ArithmeticTypedEnvironmentSyntax.lambda_rename;reflexivity. Qed.
Lemma head_subst p L i z f:subst_formula f (head_at p L i z)=head_at (sub f p) (subst_term f L) (subst_term f i) (subst_term f z). Proof. unfold head_at,digit,Not;cbn [subst_formula];rewrite bounded_digit_subst,ArithmeticTypedEnvironmentSyntax.lambda_subst;cbn [subst_term];rewrite ArithmeticParallelPassBounds.runs_subst;reflexivity. Qed.
Lemma heads_ext p q L (E:forall j,p j=q j):heads p L=heads q L. Proof. unfold heads,digits_bound;rewrite (E 10),(E 5);f_equal;apply head_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma heads_rename p L f:rename_formula f (heads p L)=heads (ren f p) (rename_term f L). Proof. unfold heads,digits_bound;rewrite all_block_rename,head_rename,up_rename;cbn [rename_term];rewrite ArithmeticParallelPassBounds.runs_rename;f_equal;apply head_ext;intro j;apply up_rename. Qed.
Lemma heads_subst p L f:subst_formula f (heads p L)=heads (sub f p) (subst_term f L). Proof. unfold heads,digits_bound;rewrite ArithmeticUniversalBlocks.block_subst,head_subst,lifted_up;cbn [subst_term];rewrite ArithmeticParallelPassBounds.runs_subst;f_equal;apply head_ext;intro j;apply lifted_up. Qed.
Lemma result_ext p q normal n u y L (E:forall j,p j=q j):result p normal n u y L=result q normal n u y L.
Proof. unfold result,fixed,ArithmeticNormalReductionInvariant.normal;repeat rewrite E;destruct normal;rewrite ?(heads_ext p q L E);reflexivity. Qed.
Lemma result_rename p normal n u y L f:rename_formula f (result p normal n u y L)=result (ren f p) normal (rename_term f n) (rename_term f u) (rename_term f y) (rename_term f L).
Proof. unfold result;cbn [rename_formula];rewrite fixed_rename;destruct normal;rewrite ?heads_rename;reflexivity. Qed.
Lemma result_subst p normal n u y L f:subst_formula f (result p normal n u y L)=result (sub f p) normal (subst_term f n) (subst_term f u) (subst_term f y) (subst_term f L).
Proof. unfold result,fixed,ArithmeticNormalReductionInvariant.normal,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite !ArithmeticCheckerFacts.fact_subst;destruct normal;rewrite ?heads_subst;reflexivity. Qed.
Lemma validity_ext p q normal n t u y L (E:forall j,p j=q j):validity p normal n t u y L=validity q normal n t u y L. Proof. unfold validity,history;rewrite (E 5),(E 15),(E 10), (result_ext p q normal n u y L E);reflexivity. Qed.
Lemma validity_rename p normal n t u y L f:rename_formula f (validity p normal n t u y L)=validity (ren f p) normal (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f y) (rename_term f L).
Proof. unfold validity;cbn [rename_formula];rewrite history_rename,result_rename;reflexivity. Qed.
Lemma validity_subst p normal n t u y L f:subst_formula f (validity p normal n t u y L)=validity (sub f p) normal (subst_term f n) (subst_term f t) (subst_term f u) (subst_term f y) (subst_term f L).
Proof. unfold validity,history;cbn [subst_formula];rewrite ArithmeticNormalHistorySyntax.history_subst,ArithmeticParallelPassBounds.runs_subst,result_subst;reflexivity. Qed.
Lemma row_ext p q normal n t u (E:forall j,p j=q j):row p normal n t u=row q normal n t u. Proof. unfold row,history_bound;rewrite (E 5),(E 10);f_equal;apply validity_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma row_rename p normal n t u f:rename_formula f (row p normal n t u)=row (ren f p) normal (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold row,history_bound;rewrite all_block_rename,validity_rename,!up_rename;cbn [rename_term];rewrite ArithmeticNormalHistorySyntax.limit_rename,!ArithmeticParallelPassBounds.runs_rename;f_equal;apply validity_ext;intro j;apply up_rename. Qed.
Lemma row_subst p normal n t u f:subst_formula f (row p normal n t u)=row (sub f p) normal (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold row,history_bound;rewrite ArithmeticUniversalBlocks.block_subst,validity_subst,!lifted_up;cbn [subst_term];rewrite ArithmeticNormalHistorySyntax.limit_subst,!ArithmeticParallelPassBounds.runs_subst;f_equal;apply validity_ext;intro j;apply lifted_up. Qed.
Lemma row_bounded p normal n t u:bounded (row p normal n t u). Proof. unfold row,validity,result,fixed,ArithmeticNormalReductionInvariant.normal,ArithmeticNormalizedFacts.fact,heads,head_at,digit,Not;destruct normal;repeat first [apply alls_bounded|apply bounded_imp|apply bounded_and|apply bounded_or|apply ArithmeticNormalHistorySyntax.history_bounded|apply ArithmeticCheckerFacts.fact_bounded|apply digit_bounded|apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|constructor]. Qed.
Definition build G p normal n t u (go:forall K f,move G K f->forall y L,
 derives K (history (ren f p) (rename_term f n) (rename_term f t) y L)->derives K (result (ren f p) normal (rename_term f n) (rename_term f u) y L)):derives G (row p normal n t u).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro;eapply (go _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 _ G _) (Var 1) (Var 0));apply here. Defined.
Definition use G p normal n t u y L (R:derives G (row p normal n t u)) (H:derives G (history p n t y L)):derives G (result p normal n u y L).
Proof.
 pose (s:=fun i=>match i with 0=>L|_=>y end).
 assert (B:forall i,i<2->derives G (Le (s i) (history_bound p))).
 { intros [|[|i]] j;try lia.
   - eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact (ArithmeticNormalHistorySyntax.table_range _ _ _ _ _ _ _ _ H)|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ (ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ H))|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (assigned 2 G _ _ s B R) as A;rewrite validity_subst,!assign_up,(validity_ext _ p _ _ _ _ _ _ (fun j=>assign_up 2 s (p j))) in A;exact (imp_elim _ _ _ A H).
Defined.
Definition head_intro G p L (go:forall K f,move G K f->forall i z,derives K (Le i (rename_term f(p 10)))->derives K (digit (ren f p) (rename_term f L) i z)->derives K (Not (lambda z))):derives G (heads p L).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;eapply (go _ (fun i=>2+i) _ (Var 1) (Var 0));[apply under,here|apply here]. Unshelve. intros A H;do 2 apply under;apply push;exact H. Defined.
Definition head_use G p L i z (H:derives G (heads p L)) (I:derives G (Le i (p 10))) (D:derives G (digit p L i z)):derives G (Not (lambda z)).
Proof.
 pose (s:=fun j=>match j with 0=>z|_=>i end);assert (B:forall j,j<2->derives G (Le (s j) (digits_bound p))).
 { intros [|[|j]] h;try lia;[eapply transitive;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)|apply ArithmeticDigitBounds.extend_left]|eapply transitive;[exact I|apply ArithmeticAdditionCancellation.extend_right]]. }
 pose proof (assigned 2 G _ _ s B H) as P;rewrite head_subst,assign_up,(head_ext _ p _ _ _ (fun j=>assign_up 2 s (p j))) in P;exact (imp_elim _ _ _ (imp_elim _ _ _ P I) D).
Defined.
End ArithmeticReadbackParallelCriterion.
