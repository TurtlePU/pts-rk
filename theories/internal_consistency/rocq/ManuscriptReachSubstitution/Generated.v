(** Run typed substitution on the three outputs of a common original raw
    model. The six table is allocated over that same original model. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace RawViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptReachComputation Require Computation.
From ManuscriptReachSetup Require Models.
From ManuscriptReachSubstitution Require Inputs Transport Output.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped (rn f)).
Theorem from_results G W R V H L K U P a s h T
 (src:Models.models G W R V H L K)
 (body:derives G(Models.row V H L K(Computation.body_fields a)))
 (operand:derives G(Models.row V H L K(Computation.operand_fields a)))
 (include_raw:derives G(Le W U))(dst:derives G(RawViews.old U P))
 (cuts:derives G(Computation.old_cuts U P(Inputs.output a s h T))):derives G(Output.result U V L a).
Proof.
 eapply(Transport.at_raw _ _ _ _ _ _ _ _ _ _ _ _ src include_raw dst body operand).
 intros J f m six models br ur. rewrite Output.result_ren.
 pose proof(m _ cuts)as rows;rewrite Computation.old_cuts_ren in rows.
 pose(aa:=Inputs.output(act f a)(rn f s)(rn f h)(rn f T)).
 change(derives J(Computation.old_cuts(rn f U)(rn f P)aa))in rows.
 pose(cs:=and_left _ _ _ rows). pose(cm:=and_left _ _ _(and_right _ _ _ rows)).
 pose(ct:=and_right _ _ _(and_right _ _ _ rows)).
 refine(Output.put _ _ _ _ _ _ _ _ (Workspace.field _ _ _ _ _ 3 cs)
   (Workspace.field _ _ _ _ _ 3 cm)(Workspace.field _ _ _ _ _ 3 ct) _).
 apply(Computation.from_cuts _ _ _ _ _ _ _ aa (Models.raw models)(Models.six models)(Models.labels models)).
 - rewrite Inputs.body_move in br;exact br.
 - exact ur.
 - exact rows.
Qed.
Print Assumptions from_results.
