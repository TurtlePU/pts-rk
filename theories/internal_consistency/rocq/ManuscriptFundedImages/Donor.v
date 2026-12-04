(** Recover the scoped replacement at the current cutoff in a source-sized model. *)
From Stdlib Require Import List.
From ManuscriptCutScope Require Board Banks Rows Tip Hidden.
From ManuscriptCutTip Require Scoped.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptFundedSource Require Fees Bill.
From ManuscriptFundedEntrance Require Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation sc W R n t:=(fact R(Succ W)Scope[n;t]).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition open_at G e w tape seed base g n Z
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fee:derives G(Fees.conditions e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces true e w tape seed))
 (length:derives G(Le(w 5)(e 1)))(tip:derives G(fact(e 6)(Succ(e 5))Natural[w 2;n]))
 (use:forall J f,mv G J f->forall R S T,
 let W:=rn f(e 1) in derives J(raw(Scoped.width W)R)->derives J(raw(Board.width W)S)->
 derives J(raw(Board.output W)T)->derives J(sc(Scoped.width W)R(rn f n)(rn f(w 4)))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 pose(funded:=Bill.paid G e geo fee).
 assert(board:derives G(Le(Board.price(e 1))(e 7)))by part funded.
 eapply(Banks.allocate G(e 1));intros J f m R S T sr cs pt.
 pose proof(m _ setup)as st;rewrite CutBranches.setup_ren in st.
 pose proof(m _ geo)as gm;rewrite Tip.geometry_ren in gm.
 pose proof(m _ board)as paid;cbn [rename_formula]in paid;rewrite Hidden.price_ren in paid.
 pose proof(m _ root)as data;unfold Original.data in data;cbn [rename_formula] in data;rewrite !fact_rename in data.
 pose proof(m _ trace)as tr;rewrite Tip.trace_ren in tr.
 pose proof(m _ tip)as num;rewrite fact_rename in num.
 assert(a:derives J(Scoped.account(rn f(e 1))R(rn f(w 5))(rn f n)(rn f(w 4)))).
 { eapply(Tip.account J(act f e)(act f w)(rn f tape)(rn f seed)(rn f base)(rn f n)R gm);
   first[exact sr|exact tr|exact num|exact paid|exact(m _ length)|part (and_left _ _ _ st)|part (and_right _ _ _ st)|part data]. }
 apply(use J f m R S T sr cs pt);part a.
Qed.
Print Assumptions open_at.
