(** Actual original and observer models with an explicit common ceiling on
    all four witnesses. The formula is bounded, so it can occur in EA
    induction or finite comprehension. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerFacts
 ArithmeticCheckerProgram ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFiniteSetActions
 ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution ArithmeticLocalAssignments
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticOrderDeductions
 ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticRelativeHornSyntax ArithmeticBoundedClauseSyntax
 ArithmeticClauseRenaming ArithmeticGroundHornSyntax ArithmeticOriginalModelExistence ArithmeticNumericConstructors ArithmeticFormulaActions ArithmeticDigitSubstitution.
From PTSrk.FiniteObservations Require ObservationProgram ArgumentSelection.
From ManuscriptArithmeticTerminal Require Import FreshTest FreshTable MarkerPrice Observability.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticLocalAssignments.ArithmeticLocalAssignments.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation sh:=shift_term.
Local Abbreviation rn:=rename_term.
Local Abbreviation block:=ArithmeticBoundedQuantifierBlocks.exists_block.
Local Abbreviation cap:=ArithmeticFiniteSetActions.capacity.
Definition within K t:=block 4 K (supports (Var 3) (Var 2) (Var 1) (Var 0) (up 4 t)).
Lemma within_ren K t f:rename_formula f(within K t)=within (rn f K)(rn f t).
Proof. unfold within;rewrite ArithmeticBoundedClauseSyntax.block_rename,supports_ren,ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma block_sub k:forall K A f,subst_formula f(block k K A)=
 block k (subst_term f K) (subst_formula (ArithmeticGroundHornSyntax.lifts k f) A).
Proof. induction k;intros;cbn [ArithmeticBoundedQuantifierBlocks.exists_block BEx subst_formula ArithmeticGroundHornSyntax.lifts];[reflexivity|].
 rewrite IHk,ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma within_sub K t f:subst_formula f(within K t)=within (subst_term f K)(subst_term f t).
Proof. unfold within;rewrite block_sub,supports_sub,ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma small K t:bounded (within K t).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold supports;
 apply bounded_and;[apply ArithmeticHornModelSubstitution.original_model_bounded|].
 apply bounded_and;[apply fact_bounded|]. apply bounded_and.
 - apply ArithmeticLeastModelSubstitution.least_bounded,ArithmeticRelativeHornSyntax.operator_bounded.
 - apply bounded_ex,fact_bounded.
Qed.
Lemma witness G K t W R V H (bounds:forall i,i<4->derives G(Le (nth i [H;V;R;W] Zero) K))
 (D:derives G(supports W R V H t)):derives G(within K t).
Proof.
 pose (a:=fun i=>nth i [H;V;R;W] Zero).
 unfold within;rewrite <-(tail_formula 4 a (block 4 _ _)).
 apply ArithmeticBoundedBlockSubstitution.introduce.
 - intros i I;rewrite assign_before,tail_term by exact I;exact (bounds i I).
 - rewrite supports_sub,assign_up;exact D.
Qed.
Lemma open_bounds G K t Z (D:derives G(within K t))
 (use:forall J f W R V H, (forall A,derives G A -> derives J(rename_formula f A)) ->
  (forall i,i<4->derives J(Le (nth i [H;V;R;W] Zero) (rn f K))) ->
  derives J(supports W R V H (rn f t)) -> derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 4);[|exact D].
 apply (use _ (fun i=>4+i) (Var 3) (Var 2) (Var 1) (Var 0)).
 - intros A P;apply under,ArithmeticBoundedQuantifierBlocks.push,P.
 - intros [|[|[|[|i]]]] l;try lia;apply under;apply (ArithmeticClauseAssignments.variable_bound 4);lia.
 - apply here.
Qed.
Lemma weaken G K L t (B:derives G(Le K L)) (D:derives G(within K t)):derives G(within L t).
Proof.
 eapply open_bounds;[exact D|]. intros J f W R V H mv lim rows;rewrite within_ren.
 eapply witness;[intros i I;eapply ArithmeticOrderDeductions.transitive;[apply lim,I|exact (mv _ B)]|exact rows].
Qed.
Lemma sound G K t (D:derives G(within K t)):derives G(possible t).
Proof.
 eapply open_bounds;[exact D|]. intros J f W R V H mv lim rows;rewrite possible_ren;
 eapply Observability.witness;exact rows.
Qed.
Lemma rejects G K:derives G(Not(within K var0)).
Proof. apply imp_intro;eapply imp_elim;[apply Observability.variable|eapply sound;apply here]. Qed.
