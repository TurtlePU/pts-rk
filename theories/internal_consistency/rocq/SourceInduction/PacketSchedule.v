(** One bounded induction formula for all queries to the original checker.
    A query may use a later row of the same segment, so siblings can be
    opened at a common carrier. *)
From SourceInduction Require Export SourceLengths.
From PTSrk.SelfConsistency Require Export ArithmeticUniversalBlocks ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticBoundedDigitSubstitution ArithmeticFormulaActions
 ArithmeticSubstitutionComposition ArithmeticFormulaSubstitution ArithmeticFiniteSetActions
 ArithmeticTowerRowSyntax ArithmeticClauseFormula ArithmeticCallBounds ArithmeticClauseInvariant
 ArithmeticHornInstanceSyntax ArithmeticCheckerRules ArithmeticStrongInduction ArithmeticDiscreteOrder.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses.
Local Abbreviation rn := rename_term.
Local Abbreviation digit := ArithmeticBoundedDigits.digitF.
Local Abbreviation segment := ArithmeticTowerSyntax.segment.

Definition packet P q c j := subst_formula (fun n => match n with 0=>j | 1=>c | _=>q end) P.
Lemma packet_ren P q c j f : rename_formula f (packet P q c j) = packet P (rn f q) (rn f c) (rn f j).
Proof. unfold packet; rewrite ArithmeticFormulaActions.rename_subst_formula; apply ArithmeticFormulaSubstitution.subst_formula_ext;
 intros [|[|n]]; reflexivity. Qed.
Lemma packet_sub P q c j s : subst_formula s (packet P q c j) = packet P (subst_term s q) (subst_term s c) (subst_term s j).
Proof. unfold packet; rewrite ArithmeticSubstitutionComposition.formula_comp; apply ArithmeticFormulaSubstitution.subst_formula_ext;
 intros [|[|n]]; reflexivity. Qed.

(** Environment slots are source carrier, source checker, segment height,
    digit bound, radix width, segment code, starting row and starting digit. *)
Definition frame (e:nat->term) := And (segment (e 2) (e 3) (e 4) (e 5))
 (And (digit (e 5) (e 4) (e 6) (e 7)) (Le (e 0) (e 7))).
Definition ambient := frame Var.
Lemma frame_sub e s : subst_formula s (frame e) = frame (replaced s e).
Proof. unfold frame; cbn [subst_formula]; rewrite ArithmeticTowerRowSyntax.segment_subst,
 ArithmeticBoundedDigitSubstitution.bounded_digit_subst; reflexivity. Qed.
Lemma frame_ren e f : rename_formula f (frame e) = frame (acted f e).
Proof. unfold frame; cbn [rename_formula]; rewrite ArithmeticTowerRowSyntax.segment_rename,
 ArithmeticBoundedDigitSubstitution.bounded_digit_rename; reflexivity. Qed.
Definition ceiling (e:nat->term) := Add (e 0) (Add (e 2) (e 3)).
Definition request k (e:nat->term) c p l i q := And (binary_row (e 0) (e 1) c p l)
 (And (Le (index k (e 6) l) i) (And (Le i (e 2)) (digit (e 5) (e 4) i q))).
Definition query k P e c j p l i q := Imp (request k e c p l i q) (packet P q c j).
Lemma query_sub k P e c j p l i q s : subst_formula s (query k P e c j p l i q) =
 query k P (replaced s e) (subst_term s c) (subst_term s j) (subst_term s p) (subst_term s l)
 (subst_term s i) (subst_term s q).
Proof. unfold query,request,binary_row,index; cbn [subst_formula]; rewrite fact_subst,
 ArithmeticBoundedDigitSubstitution.bounded_digit_subst,packet_sub; cbn [map subst_term];
 rewrite ArithmeticCallSyntax.numeral_subst; reflexivity. Qed.
Definition scheduled k P e c j := alls 4 (ceiling e)
 (query k P (fun n=>up 4 (e n)) (up 4 c) (up 4 j) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition template k P := scheduled k P (fun n=>Var (S (S n))) (Var 1) (Var 0).
Lemma scheduled_sub k P e c j s : subst_formula s (scheduled k P e c j) =
 scheduled k P (replaced s e) (subst_term s c) (subst_term s j).
Proof. unfold scheduled; rewrite ArithmeticUniversalBlocks.block_subst,query_sub,!ArithmeticGroundHornSyntax.lifted_up.
 unfold query,request,ceiling,replaced; rewrite !ArithmeticGroundHornSyntax.lifted_up; reflexivity. Qed.
Lemma template_exact k P e c j : result (template k P) e c j = scheduled k P e c j.
Proof. unfold result,template; rewrite scheduled_sub; reflexivity. Qed.
Lemma template_bounded k P (B:bounded P) : bounded (template k P).
Proof. unfold template,scheduled; apply alls_bounded,bounded_imp.
 - unfold request; repeat first [apply fact_bounded|apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and|constructor].
 - exact (ArithmeticFiniteSetActions.substitution_bounded _ B _).
Qed.

Lemma answer k P G e c j p l i q
 (S:derives G (scheduled k P e c j)) (B:derives G (binary_row (e 0) (e 1) c p l))
 (I:derives G (Le (index k (e 6) l) i)) (H:derives G (Le i (e 2)))
 (Q:derives G (Le q (e 3))) (D:derives G (digit (e 5) (e 4) i q)):
 derives G (packet P q c j).
Proof.
 pose (a:=fun n:nat=>match n with 0=>q|1=>i|2=>l|_=>p end).
 assert (bound:forall n,n<4 -> derives G (Le (a n) (ceiling e))).
 { intros [|[|[|n]]] _; unfold a,ceiling.
   - eapply transitive; [exact Q|]; eapply transitive; apply ArithmeticDigitBounds.extend_left.
   - eapply transitive; [exact H|]; eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left].
   - eapply transitive; [apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ _ 2 B)|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive; [apply ArithmeticDiscreteOrder.reflects; exact (field_bound _ _ _ _ _ 1 B)|apply ArithmeticAdditionCancellation.extend_right]. }
 pose proof (ArithmeticUniversalBlocks.assigned 4 _ _ _ a bound S) as T.
 rewrite query_sub,!ArithmeticLocalAssignments.assign_up in T. unfold replaced in T.
 unfold query,request in T; rewrite !ArithmeticLocalAssignments.assign_up in T.
 eapply imp_elim; [exact T|]. apply and_intro; [exact B|apply and_intro; [exact I|apply and_intro; assumption]].
Qed.
Print Assumptions template_bounded.
Print Assumptions answer.
