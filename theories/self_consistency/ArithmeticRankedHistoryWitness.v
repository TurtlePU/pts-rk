(** Inside the induction on history digits, keep rank and provenance on
    one numerical label. The observer and the label may change at a pass,
    while the two finite storage bounds remain fixed throughout the history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticRankedHistoryDescent ArithmeticRankedOccurrenceInduction ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticTypedContractumInitialization
 ArithmeticRankedRedexProgram ArithmeticContractumStampStore ArithmeticZeroStampObservation ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticCheckerFacts ArithmeticHornModelSubstitution ArithmeticRelativeHornSyntax ArithmeticLeastModelSubstitution ArithmeticFiniteSetActions
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping
 ArithmeticDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticSourceModelWitnesses.
Module ArithmeticRankedHistoryWitness.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticRankedOccurrenceInduction.ArithmeticRankedOccurrenceInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation sub:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation row:=ArithmeticContractumStampStore.row.
Local Abbreviation stored:=ArithmeticContractumStampStore.stored.
Local Abbreviation certified:=ArithmeticTypedContractumInitialization.certified.
Local Abbreviation history:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition node A (p:fs) k n t g R V Z l h:=And (row (p 7) R k n t g V Z l h) (test A p k n t l g h).
Definition decorated A (p:fs) k n t g R:=exists_block 4 (p 6)
 (node A (ren (fun j=>4+j) p) (up 4 k) (up 4 n) (up 4 t) (up 4 g) (up 4 R) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition inside A (p:fs) k n t g R:=And (raw (p 7) R (Succ (p 7))) (decorated A p k n t g R).
Definition live A (p:fs) k n t g:=BEx (cap (Succ (p 7))) (inside A (ren S p) (shift_term k) (shift_term n) (shift_term t) (shift_term g) (Var 0)).
Lemma node_ext A p q k n t g R V Z l h (E:forall j,p j=q j):node A p k n t g R V Z l h=node A q k n t g R V Z l h.
Proof. unfold node;rewrite (E 7),(test_ext A p q _ _ _ _ _ _ E);reflexivity. Qed.
Lemma node_ren A p k n t g R V Z l h f:rename_formula f (node A p k n t g R V Z l h)=node A (ren f p) (rn f k) (rn f n) (rn f t) (rn f g) (rn f R) (rn f V) (rn f Z) (rn f l) (rn f h).
Proof. unfold node;cbn [rename_formula];rewrite ArithmeticContractumStampStore.row_ren,test_rename;reflexivity. Qed.
Lemma node_sub A p k n t g R V Z l h f:subst_formula f (node A p k n t g R V Z l h)=node A (sub f p) (subst_term f k) (subst_term f n) (subst_term f t) (subst_term f g) (subst_term f R) (subst_term f V) (subst_term f Z) (subst_term f l) (subst_term f h).
Proof. unfold node;cbn [subst_formula];rewrite ArithmeticContractumStampStore.row_sub,test_subst;reflexivity. Qed.
Lemma dec_ext A p q k n t g R (E:forall j,p j=q j):decorated A p k n t g R=decorated A q k n t g R.
Proof. unfold decorated;rewrite (E 6);f_equal;apply node_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma dec_ren A p k n t g R f:rename_formula f (decorated A p k n t g R)=decorated A (ren f p) (rn f k) (rn f n) (rn f t) (rn f g) (rn f R).
Proof. unfold decorated;rewrite block_rename,node_ren,!up_rename;f_equal;apply node_ext;intro j;apply up_rename. Qed.
Lemma dec_sub A p k n t g R f:subst_formula f (decorated A p k n t g R)=decorated A (sub f p) (subst_term f k) (subst_term f n) (subst_term f t) (subst_term f g) (subst_term f R).
Proof. unfold decorated;rewrite ArithmeticGroundHornSyntax.block_subst,node_sub,!ArithmeticGroundHornSyntax.lifted_up;f_equal;apply node_ext;intro j;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma inner_ext A p q k n t g R (E:forall j,p j=q j):inside A p k n t g R=inside A q k n t g R.
Proof. unfold inside;rewrite (E 7),(dec_ext A p q _ _ _ _ _ E);reflexivity. Qed.
Lemma inner_ren A p k n t g R f:rename_formula f (inside A p k n t g R)=inside A (ren f p) (rn f k) (rn f n) (rn f t) (rn f g) (rn f R).
Proof. unfold inside;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,dec_ren;reflexivity. Qed.
Lemma inner_sub A p k n t g R f:subst_formula f (inside A p k n t g R)=inside A (sub f p) (subst_term f k) (subst_term f n) (subst_term f t) (subst_term f g) (subst_term f R).
Proof. unfold inside;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,dec_sub;reflexivity. Qed.
Lemma live_ext A p q k n t g (E:forall j,p j=q j):live A p k n t g=live A q k n t g.
Proof. unfold live;rewrite (E 7);f_equal;apply inner_ext;intro j;unfold ren;rewrite E;reflexivity. Qed.
Lemma live_ren A p k n t g f:rename_formula f (live A p k n t g)=live A (ren f p) (rn f k) (rn f n) (rn f t) (rn f g).
Proof. unfold live,BEx;cbn [rename_formula rename_term];rewrite inner_ren,!rename_shift;f_equal;f_equal;apply inner_ext;intro j;apply rename_shift. Qed.
Lemma live_sub A p k n t g f:subst_formula f (live A p k n t g)=live A (sub f p) (subst_term f k) (subst_term f n) (subst_term f t) (subst_term f g).
Proof. unfold live,BEx;cbn [subst_formula subst_term];rewrite inner_sub,!ArithmeticDigitSubstitution.lift_shift;f_equal;f_equal;apply inner_ext;intro j;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma live_bounded A p k n t g:bounded (live A p k n t g).
Proof. apply bounded_ex,bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|];apply exists_bounded;unfold node,row;apply bounded_and;[apply bounded_and|apply test_bounded].
 - apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
 - apply ArithmeticCheckerFacts.fact_bounded.
Qed.
Definition invariant A:motive:=Motive (fun p k n t _ g _=>live A p k n t g)
 (fun p k n t _ g _=>live_bounded A p k n t g) (fun p q k n t _ g _=>live_ext A p q k n t g)
 (fun p k n t _ g _=>live_ren A p k n t g) (fun p k n t _ g _=>live_sub A p k n t g).
Definition erase G A p k n t g (D:derives G (live A p k n t g)):derives G (certified (p 6) (p 7) k n t g).
Proof. refine (ArithmeticBoundedBlockMapping.map_block 1 (cap (Succ (p 7))) G _ _ _ D);apply and_intro;[eapply and_left;apply here|].
 eapply (ArithmeticBoundedBlockMapping.map_block 4 (shift_term (p 6)));[eapply and_left;apply here|eapply and_right;apply here].
Qed.
Theorem endpoint G A p x (R:ArithmeticRankedHistoryDescent.rule G (invariant A) p)
 (H:derives G (history (p 0) (p 1) (p 2) x (p 5) (p 4) (p 3))) (L:derives G (live A p (p 4) (p 2) x (p 8))):
 derives G (certified (p 6) (p 7) Zero (p 2) (p 5) (p 8)).
Proof. exact (erase G A p Zero (p 2) (p 5) (p 8) (ArithmeticRankedHistoryDescent.descend _ (invariant A) p x R H L)). Qed.
End ArithmeticRankedHistoryWitness.
Print Assumptions ArithmeticRankedHistoryWitness.endpoint.
