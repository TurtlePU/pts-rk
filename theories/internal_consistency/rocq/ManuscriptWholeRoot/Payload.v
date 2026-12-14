(** Read an existing source-six payload at the exact subject wires selected
    by the root. Both receipts refer to the same tagger and original key. *)
From Stdlib Require Import List.
From ManuscriptWholeRoot Require Writer.
From ManuscriptSourceSix Require TypingGoal TaggerFunction.
From ManuscriptArithmeticDecoration Require TagPackets TagInductionRules Storage SubjectTags.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require GradeInduction HeadFacts.
From ManuscriptObservationCost Require Payment.
From PTSrk.SelfConsistency Require Import ArithmeticFactTransport ArithmeticFormulaActions
 ArithmeticBoundedQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks.
Import ListNotations ArithmeticClauseFormula.ArithmeticClauseFormula ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation empty := HeadFacts.empty.

Lemma put G z H K cert s l A g (pair : derives G (Writer.row z H K cert s l A g)) :
 derives G (Writer.written z H K s l A g).
Proof.
 pose (fit := Payment.within _ _ _ _ _ 3 (and_left _ _ _ pair)).
 apply (ex_intro _ _ cert); unfold inst, Writer.written, Writer.row, BEx,
  CertificateLabels.paired, CertificateLabels.row, GradeInduction.typed; cbn [subst_formula].
 rewrite !fact_subst; cbn [map subst_term replace_zero]; rewrite !instantiate_shift_term.
 exact (and_intro _ _ _ fit pair).
Qed.

Lemma moved z H K s l A g f : rename_formula f (Writer.written z H K s l A g) =
 Writer.written (rn f z) (rn f H) (rn f K) (rn f s) (rn f l) (rn f A) (rn f g).
Proof.
 unfold Writer.written, Writer.row, BEx; cbn [rename_formula]; rewrite SignedGraft.pair_ren.
 rewrite !ArithmeticFormulaActions.rename_shift; reflexivity.
Qed.

Theorem from_payload G e z H K c s l A g
 (model : derives G (SubjectTags.model (Storage.ceiling (e 0)) (e 2)))
 (fixed : derives G (TagPackets.ready_formula (e 0) (e 2) c s l))
 (has : derives G (TypingGoal.payload e z H z K Zero empty empty c A g)) :
 derives G (Writer.written z H K s l A g).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate; [|exact has].
 match goal with |-derives (?F::?C) _ =>
   pose (m := ArithmeticSourceModelWitnesses.under_block 3 G (TypingGoal.cap e z) F);
   pose (data := here C F) end.
 unfold ArithmeticQuantifierBlocks.raise; rewrite moved.
 pose (src := and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ data)))).
 pose (pair := and_right _ _ _ data).
 pose proof (m _ model) as tagger; rewrite TagInductionRules.model_ren in tagger.
 pose proof (m _ fixed) as requested; rewrite TagPackets.formula_ren in requested.
 pose (eq := TaggerFunction.unique _ _ _ _ _ _ _ _ tagger src (and_left _ _ _ requested)).
 pose (subject := and_left _ _ _ eq). pose (marks := and_right _ _ _ eq).
 apply (put _ _ _ _ (Var 0)); apply and_intro.
 - eapply (ArithmeticFactTransport.transport _ _ _ Rule
    [Zero;empty;empty;Var 0;Var 2;up 3 A;up 3 g] _);
   [repeat split; first [exact subject|apply eq_reflexivity|exact tt]|exact (and_left _ _ _ pair)].
 - eapply (ArithmeticFactTransport.transport _ _ _ Tree [Var 0;Var 1] _);
   [repeat split; first [exact marks|apply eq_reflexivity|exact tt]|exact (and_right _ _ _ pair)].
Qed.
Print Assumptions from_payload.
