(** Every physical subterm of an accepted binary has its own binary row in
    the original checker, with length bounded by the original length. *)
From Stdlib Require Import List Lia.
From SourceInduction Require SourceLengths.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks
 ArithmeticQuantifierBlocks ArithmeticWitnessAssignments ArithmeticLocalAssignments ArithmeticFiniteComprehension
 ArithmeticFiniteSetActions ArithmeticFiniteSets ArithmeticInductionSyntax ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticSourceModelWitnesses ArithmeticPairDeductions
 ArithmeticTreeCodes ArithmeticCallBounds ArithmeticCallSyntax ArithmeticSuccessorDeductions ArithmeticLogicalDeductions ArithmeticOrderDeductions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticFiniteComprehension.ArithmeticFiniteComprehension
 ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Local Abbreviation sh := shift_term.
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation bin := SourceLengths.binary_row.

Definition packet W R l x := ArithmeticBoundedQuantifierBlocks.exists_block 2 W
 (And (bin (up 2 W) (up 2 R) (up 2 x) (Var 1) (Var 0)) (Le (Var 0) (up 2 l))).
Lemma small W R l x : bounded (packet W R l x).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and; [apply fact_bounded|constructor]. Qed.
Lemma packet_sub W R l x f : subst_formula f (packet W R l x) = packet (st f W) (st f R) (st f l) (st f x).
Proof.
 unfold packet,SourceLengths.binary_row; rewrite ArithmeticGroundHornSyntax.block_subst.
 cbn [subst_formula]; rewrite fact_subst; cbn [map subst_term]; rewrite !ArithmeticGroundHornSyntax.lifted_up; reflexivity.
Qed.
Lemma packet_ren W R l x f : rename_formula f (packet W R l x) = packet (rn f W) (rn f R) (rn f l) (rn f x).
Proof.
 unfold packet,SourceLengths.binary_row; rewrite ArithmeticBoundedClauseSyntax.block_rename.
 cbn [rename_formula]; rewrite fact_rename; cbn [map rename_term]; rewrite !ArithmeticBoundedClauseSyntax.up_rename; reflexivity.
Qed.
Lemma put G W R l x p k (row : derives G (bin W R x p k)) (fits : derives G (Le k l)) :
 derives G (packet W R l x).
Proof.
 pose (a := fun i => nth i [k;p] Zero).
 eapply (ArithmeticWitnessAssignments.witnesses G 2 W _ a).
 - intros [|[|i]] ok; [exact (Payment.within _ _ _ _ _ 2 row)|exact (Payment.within _ _ _ _ _ 1 row)|lia].
 - unfold SourceLengths.binary_row; cbn [subst_formula]; rewrite fact_subst; cbn [map subst_term].
   rewrite !ArithmeticLocalAssignments.assign_up; exact (and_intro _ _ _ row fits).
Qed.

Lemma split G W R l a b (md : derives G (raw W R)) (value : derives G (packet W R l (pair_term a b))) :
 derives G (And (packet W R l a) (packet W R l b)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact value].
 match goal with |-derives (?F::?C) _ => pose (m := ArithmeticSourceModelWitnesses.under_block 2 G W F);
 pose (row := and_left _ _ _ (here C F)); pose (cap := and_right _ _ _ (here C F)) end.
 pose proof (m _ md) as original; rewrite model_rename in original.
 unfold up in row; rewrite ArithmeticCallSyntax.pair_rename in row.
 unfold ArithmeticQuantifierBlocks.raise; cbn [rename_formula]; rewrite !packet_ren.
 eapply (SourceLengths.split_pair _ _ _ _ _ _ _ _ original row); intros J f u pa la pb lb x y sizes.
 cbn [rename_formula]; rewrite !packet_ren.
 apply and_intro.
 - eapply put; [exact x|]. eapply transitive; [|exact (u _ cap)].
   apply ArithmeticCallBounds.forget_successor; exact (SourceLengths.left_gap _ _ _ _ sizes).
 - eapply put; [exact y|]. eapply transitive; [|exact (u _ cap)].
   apply ArithmeticCallBounds.forget_successor; exact (SourceLengths.right_gap _ _ _ _ sizes).
Qed.

Definition family W R l := packet (sh W) (sh R) (sh l) (Var 0).
Definition system W R l T := realizes (family W R l) T (Succ W).
Lemma system_ren W R l T f : rename_formula f (system W R l T) = system (rn f W) (rn f R) (rn f l) (rn f T).
Proof.
 unfold system,family; rewrite realizes_rename,packet_ren,!ArithmeticFormulaActions.rename_shift; reflexivity.
Qed.
Lemma member_at G W R l T x (s : derives G (system W R l T)) (within : derives G (Le x W)) :
 derives G (Iff (member T x) (packet W R l x)).
Proof.
 pose proof (use_member _ _ _ _ x s (ArithmeticSuccessorDeductions.successor_monotone _ _ _ within)) as r.
 unfold inst,family in r; rewrite packet_sub,!ArithmeticEquality.instantiate_shift_term in r; exact r.
Qed.

Lemma closed_system G W R l T (md : derives G (raw W R)) (s : derives G (system W R l T)) :
 derives G (PhysicalOccurrence.closed W T).
Proof.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 W G _ s) as ss.
 unfold ArithmeticQuantifierBlocks.raise in ss; rewrite system_ren in ss.
 pose proof (ArithmeticBoundedQuantifierBlocks.push 2 W G _ md) as mm.
 unfold ArithmeticQuantifierBlocks.raise in mm; rewrite model_rename in mm.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |- derives ?J _ =>
 pose (data := ltac:(do 2 apply under;exact ss):derives J _);
 pose (original := ltac:(do 2 apply under;exact mm):derives J _);
 pose (bound := ltac:(apply under,here):derives J (Le (pair_term (Var 1) (Var 0)) (up 2 W)));
 pose (pr := imp_elim _ _ _ (and_left _ _ _ (member_at _ _ _ _ _ _ data bound)) (here _ _)) end.
 pose (both := split _ _ _ _ _ _ original pr).
 apply and_intro.
 - eapply imp_elim; [eapply and_right; eapply member_at; [exact data|]|exact (and_left _ _ _ both)].
   eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|exact bound].
 - eapply imp_elim; [eapply and_right; eapply member_at; [exact data|]|exact (and_right _ _ _ both)].
   eapply transitive; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact bound].
Qed.

Theorem from_occurrence G W R c p l x (md : derives G (raw W R)) (root : derives G (bin W R c p l))
 (fits : derives G (Le x W)) (physical : derives G (PhysicalOccurrence.occurs W c x)) : derives G (packet W R l x).
Proof.
 eapply ex_elim; [exact (ArithmeticFiniteSets.separation G (family W R l) (Succ W) (small _ _ _ _))|].
 match goal with |- derives (?F::?C) _ =>
 pose (m := ArithmeticSourceModelWitnesses.under_binder G F); pose (new := here C F);
 pose (s := and_right _ _ _ new); pose (size := and_left _ _ _ new) end.
 match goal with |-derives ?J _ => assert (represented : derives J (system (sh W) (sh R) (sh l) (Var 0))) by
 (unfold system,family; replace (packet (sh (sh W)) (sh (sh R)) (sh (sh l)) (Var 0)) with
    (ArithmeticInductionSyntax.insert (family W R l));
 [exact s|unfold ArithmeticInductionSyntax.insert,family; rewrite packet_ren,!ArithmeticFormulaActions.rename_shift;reflexivity]) end.
 pose proof (m _ md) as raw0; rewrite model_rename in raw0.
 pose proof (m _ root) as checked; rewrite SourceLengths.binary_ren in checked.
 pose proof (m _ physical) as hit; rewrite PhysicalOccurrence.occurs_ren in hit.
 unfold shift_formula; rewrite packet_ren.
 eapply imp_elim; [exact (and_left _ _ _ (member_at _ _ _ _ _ _ represented (m _ fits)))|].
 eapply (PhysicalOccurrence.use_set _ _ (Var 0) _ _ hit size (closed_system _ _ _ _ _ raw0 represented)).
 eapply imp_elim; [exact (and_right _ _ _ (member_at _ _ _ _ _ _ represented (Payment.within _ _ _ _ _ 0 checked)))|].
 exact (put _ _ _ _ _ _ _ checked (reflexive _ _)).
Qed.
Print Assumptions split.
Print Assumptions from_occurrence.
