(** Bounded induction invariant for the physical original source tree. *)
From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticCallBounds
 ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallEnvelope ArithmeticPairEnvelope ArithmeticNumericEnvelopes
 ArithmeticNaturalTotality ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticDigitSubstitution ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticLocalAssignments
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks
 ArithmeticWitnessAssignments ArithmeticPositiveClosureSyntax ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution
 ArithmeticRelativeHornActions ArithmeticSourcePremiseInduction ArithmeticSourceTreeInduction.
From ManuscriptArithmeticDecoration Require Import SubjectTags Storage RuleStorage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
Local Abbreviation rn := rename_term.
Local Abbreviation st := subst_term.
Definition typed j := BEx j (Eq (unary CVar (Var 0)) (shift_term j)).
Definition ready_formula W H c d m := And (SubjectTags.row (ceiling W) H c d m) (And (paid c d) (paid c m)).
Definition packet W H c := exists_block 2 (ceiling W)
 (ready_formula (up 2 W) (up 2 H) (up 2 c) (Var 1) (Var 0)).
Definition template := Imp (typed (Var 0)) (packet (Var 2) (Var 4) (Var 1)).
Definition ambient := SubjectTags.model (ceiling (Var 0)) (Var 2).

Lemma ceiling_sub W s : st s (ceiling W)=ceiling (st s W).
Proof. unfold ceiling,exponent; cbn [st]; rewrite ArithmeticCallEnvelope.level_subst; reflexivity. Qed.
Lemma ceiling_ren W f : rn f (ceiling W)=ceiling (rn f W).
Proof. unfold ceiling,exponent; cbn [rn]; rewrite ArithmeticCallEnvelope.level_rename; reflexivity. Qed.
Lemma formula_sub W H c d m s : subst_formula s (ready_formula W H c d m)=
 ready_formula (st s W) (st s H) (st s c) (st s d) (st s m).
Proof. unfold ready_formula,SubjectTags.row,paid; cbn [subst_formula]; rewrite fact_subst; cbn [map st]; rewrite ceiling_sub; reflexivity. Qed.
Lemma formula_ren W H c d m f : rename_formula f (ready_formula W H c d m)=
 ready_formula (rn f W) (rn f H) (rn f c) (rn f d) (rn f m).
Proof. unfold ready_formula,SubjectTags.row,paid; cbn [rename_formula]; rewrite fact_rename; cbn [map rn]; rewrite ceiling_ren; reflexivity. Qed.
Lemma packet_sub W H c s : subst_formula s (packet W H c) = packet (st s W) (st s H) (st s c).
Proof. unfold packet; rewrite ArithmeticGroundHornSyntax.block_subst,formula_sub,ceiling_sub,!ArithmeticGroundHornSyntax.lifted_up; reflexivity. Qed.
Lemma packet_ren W H c f : rename_formula f (packet W H c) = packet (rn f W) (rn f H) (rn f c).
Proof. unfold packet; rewrite ArithmeticBoundedClauseSyntax.block_rename,formula_ren,ceiling_ren,!ArithmeticBoundedClauseSyntax.up_rename; reflexivity. Qed.
Lemma typed_sub j s : subst_formula s (typed j) = typed (st s j).
Proof. unfold typed,BEx; cbn [subst_formula]; rewrite ArithmeticDigitSubstitution.lift_shift; reflexivity. Qed.
Lemma typed_ren j f : rename_formula f (typed j) = typed (rn f j).
Proof. unfold typed,BEx; cbn [rename_formula]; rewrite ArithmeticFormulaActions.rename_shift; reflexivity. Qed.
Lemma template_exact e c j : result template e c j = Imp (typed j) (packet (e 0) (e 2) c).
Proof. unfold result,template; cbn [subst_formula]; rewrite typed_sub,packet_sub; reflexivity. Qed.
Lemma ambient_exact e : subst_formula e ambient = SubjectTags.model (ceiling (e 0)) (e 2).
Proof. unfold ambient,SubjectTags.model,SubjectTags.table; rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst; cbn [st]; rewrite ceiling_sub; reflexivity. Qed.
Lemma small : bounded template.
Proof. unfold template,typed,packet; apply bounded_imp; [apply bounded_ex; constructor|].
 apply exists_bounded; unfold ready_formula,SubjectTags.row; repeat first [apply fact_bounded|apply bounded_and|constructor].
Qed.

Definition typed_tj G n D t T : derives G (typed (tj n D t T)).
Proof.
  unfold typed; apply (ex_intro _ _ (pair_term n (pair_term D (pair_term t T)))).
  unfold inst; cbn [subst_formula]; rewrite instantiate_shift_term.
  apply and_intro; [apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|apply eq_reflexivity].
Defined.

Definition wrong_tag G k u Z (other : k<>CVar) :
 derives G (typed (unary k u)) -> derives G Z.
Proof.
 intro C; eapply ex_elim; [exact C|]; apply false_elim.
 eapply (ArithmeticTreeDeductions.unary_distinct _ CVar k (Var 0) (shift_term u)).
 - destruct k; cbn [tag_number]; congruence.
 - unfold shift_term; rewrite <-ArithmeticArgumentPruning.unary_rename.
   eapply and_right; apply here.
Defined.
Definition not_context G n D Z := wrong_tag G GEmpty (pair_term n D) Z ltac:(discriminate).
Definition not_equality G n D t u T Z := wrong_tag G ERefl (pair_term n (pair_term D (pair_term t (pair_term u T)))) Z ltac:(discriminate).

Definition intro_packet G W H c d m (K : ready G W H c d m) : derives G (packet W H c).
Proof.
 destruct K as [Here D M]; pose (a:=fun i=>match i with 0=>m|_=>d end).
 eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ a).
 - intros [|[|i]] I; [exact (field_of_row _ _ _ _ _ _ 2 Here)|exact (field_of_row _ _ _ _ _ _ 1 Here)|lia].
 - rewrite formula_sub,!ArithmeticLocalAssignments.assign_up; apply and_intro; [exact Here|apply and_intro;assumption].
Defined.

Definition extension G J (f:nat->nat) := forall Z, derives G Z -> derives J (rename_formula f Z).
Definition open_packet G W H c Z (P : derives G (packet W H c))
 (use : forall J f, extension G J f -> forall d m, ready J (rn f W) (rn f H) (rn f c) d m ->
   derives J (rename_formula f Z)) : derives G Z.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact P].
 apply (use _ (fun i=>2+i) ltac:(intros X D; apply under,ArithmeticBoundedQuantifierBlocks.push,D) (Var 1) (Var 0)).
 - apply state; [eapply and_left|eapply and_left; eapply and_right|eapply and_right; eapply and_right]; apply here.
Defined.
Print Assumptions intro_packet.
Print Assumptions open_packet.
