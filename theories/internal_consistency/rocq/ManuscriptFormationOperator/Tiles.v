(** Install the replay board and retain the two table-code bounds needed
    to publish its measured result in the parent digit. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptFundedSource Require Fees.
From ManuscriptFormationGraph Require CutCollect CutApplication GraftBudget.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptCutOffset Require Allocate Bank.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPositiveModelTelescope ArithmeticTermTowerBounds
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticFiniteSetActions.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticPositiveModelTelescope.ArithmeticPositiveModelTelescope.
Local Abbreviation rn:=rename_term.
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac storage_bound bound:=
 pose proof(and_left _ _ _ bound)as size;
 cbn [rename_formula storage original relative carrier List.length Three.requests] in size;
 unfold storage in size; cbn [carrier original relative] in size; unfold ArithmeticFiniteSetActions.capacity,up,shift_term in size;
 cbn [rename_term] in size;repeat rewrite ArithmeticEquality.rename_term_comp in size;exact size.
Lemma open_tables G Q V U Z
 (use:forall J f,mv G J f->forall S H K,le J S(cap(rn f Q))->le J H(cap(rn f V))->
 derives J(Three.models(rn f Q)(rn f V)(rn f U)S H K)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(use_certificates G(Three.requests Q V U)Z).
 refine(use _ (fun i=>3+i) _ (Var 2)(Var 1)(Var 0) _ _ _).
 - intros F h;apply under;exact(push(Three.requests Q V U)G F h).
 - match goal with |-derives (?T::?G) _=>pose proof(and_left _ _ _(here G T))as bound end.
   unfold raise in bound;rewrite Allocate.and_ren in bound;storage_bound bound.
 - match goal with |-derives (?T::?G) _=>pose proof(and_left _ _ _(and_right _ _ _(here G T)))as bound end.
   unfold raise in bound;rewrite Allocate.and_ren in bound;storage_bound bound.
 - apply Three.installed,here.
Qed.
Definition frame W R c S H K:=CutApplication.fixed W R(Board.V W c)H(Board.Q W c)S(Board.b W)c(Board.U W)K.
Theorem ready G W R c S H K
 (tabs:derives G(Three.models(Board.Q W c)(Board.V W c)(Board.U W)S H K)):
 derives G(And(CutCollect.available(frame W R c S H K))(Fees.conditions(frame W R c S H K))).
Proof.
 pose(floor:=ArithmeticAdditionCancellation.extend_right G (it 1024(Board.b W))(Add c(GraftBudget.limit(Workspace.price(Board.b W))c))).
 pose(base:=transitive _ _ _ _ (ArithmeticTermTowerBounds.height_monotone 256 1024 ltac:(lia) G(Board.b W))floor).
 pose(aux:=ArithmeticDigitBounds.extend_left G(it 1024(Board.b W))(Add c(GraftBudget.limit(Workspace.price(Board.b W))c))).
 apply and_intro.
 - apply and_intro;[exact(and_left _ _ _ tabs)|apply and_intro;[exact(and_left _ _ _(and_right _ _ _ tabs))|]].
   apply and_intro;[exact base|apply and_intro;[apply reflexive|apply and_intro]].
   + eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact aux].
   + eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact aux].
 - apply and_intro;[apply reflexive|exact(and_intro _ _ _ floor(eq_reflexivity _ _))].
Qed.
Print Assumptions open_tables.
Print Assumptions ready.
