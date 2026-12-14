(** Install the two original typing rows over the raw table in which the
    three substitution results were constructed. Their proof keys, label
    rows and typing width are preserved. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptRoundPropagation Require Supply.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptReachSetup Require Models.
From ManuscriptFixedPass Require Allocation.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation mv := ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act f := (mapped (rn f)).

Lemma at_raw G W R V H L K U P body operand Z
 (src:Models.models G W R V H L K)
 (size:derives G(Le W U))(dst:derives G(RawViews.old U P))
 (b:derives G(Models.row V H L K body))(u:derives G(Models.row V H L K operand))
 (use:forall J f,mv G J f->forall T,
 Models.models J(rn f U)(rn f P)(rn f V)T(rn f L)(rn f K)->
 derives J(Models.row(rn f V)T(rn f L)(rn f K)(act f body))->
 derives J(Models.row(rn f V)T(rn f L)(rn f K)(act f operand))->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Supply.open_one Supply.typing G V U P);intros J f m T _ six.
 pose(old:=Models.move _ _ _ _ _ _ _ _ _ m src).
 pose proof(m _ dst)as raw;rewrite Allocation.old_ren in raw.
 pose(new:=Models.Build_models _ _ _ _ _ _ _ raw six (Models.labels old)).
 apply(use J f m T new).
 - eapply Models.copy;[exact old|exact new|exact(m _ size)|apply reflexive|apply reflexive|].
   exact(Models.move_row _ _ _ _ _ _ _ _ m b).
 - eapply Models.copy;[exact old|exact new|exact(m _ size)|apply reflexive|apply reflexive|].
   exact(Models.move_row _ _ _ _ _ _ _ _ m u).
Qed.
Print Assumptions at_raw.
