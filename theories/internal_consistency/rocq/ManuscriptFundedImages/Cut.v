(** A generated cut uses the small table for its value, and the receiving table for scope. *)
From Stdlib Require Import List Lia.
From ManuscriptFundedImages Require Donor Packet.
From ManuscriptCutScope Require Board Rows Reserve.
From ManuscriptCutTip Require Scoped.
From ManuscriptFundedBeta Require Visible.
From ManuscriptErasureSubstitute Require RawAnswer RawWrites.
From ManuscriptFundedSource Require Fees.
From ManuscriptFormationGraph Require CutSpine CutFrames CutBranches.
From ManuscriptFundedEntrance Require Original.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticTermTowerBounds ArithmeticScopeCarrier
 ArithmeticRawSubstitutionModelSyntax ArithmeticExistingRawSubstitution ArithmeticSubstitutionScope ArithmeticAdditionCancellation.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation sc W R n x:=(fact R(Succ W) Scope[n;x]).
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma build G (e w:env) n t C S P T
 (src:derives G(raw C S))(compact:derives G(raw P T))(dst:derives G(raw(e 5)(e 6)))
 (fund:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target C)P))(room:derives G(Le(ArithmeticScopeCarrier.scope_limit P)(e 5)))
 (keep:derives G(Le P(e 7)))(cutoff:derives G(Le(w 5)n))(op:derives G(sc C S n(w 4)))(body:derives G(sc C S(Succ n)t)):
 derives G(Packet.result true e w n t).
Proof.
 pose(cp:=transitive _ _ _ _ (Rows.included _ _)fund);pose(pq:=ArithmeticScopeCarrier.carrier_bound _ _ _ room).
 pose(old:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ cp src compact body).
 pose(z:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ cp pq)src dst op).
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ (ArithmeticExistingRawSubstitution.construct G C S P T n(w 5)(w 4)t
  src compact fund op body cutoff));intros J f y move value act;rewrite Packet.moved.
 pose proof(move _ compact)as cm;pose proof(move _ dst)as dm;rewrite model_rename in cm,dm.
 pose proof(move _ old)as sc0;pose proof(move _ z)as z0;rewrite fact_rename in sc0,z0.
 pose proof(move _ room)as fee;cbn [rename_formula]in fee;rewrite ArithmeticScopeCarrier.scope_limit_rename in fee.
 apply(Packet.put _ true _ _ _ _ y).
 - exact(transitive _ _ _ _ value(move _ keep)).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (move _ pq)cm dm act).
 - eapply(ArithmeticSubstitutionScope.scope_substitute J _ _ _ _ (rn f n)(rn f(w 5))(rn f(w 4))(rn f t)y fee cm dm (move _ cutoff) sc0 z0 act).
Qed.
Theorem select G e w tape seed base g n t
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fee:derives G(Fees.conditions e))
 (root:derives G(Original.data e base g))(trace:derives G(CutFrames.traces true e w tape seed))
 (length:derives G(Le(w 5)(e 1)))(tip:derives G(fact(e 6)(Succ(e 5))Natural[w 2;n]))
 (cutoff:derives G(Le(w 5)n))(body:derives G(sc(e 1)(e 2)(Succ n)t)):derives G(Packet.result true e w n t).
Proof.
 eapply(Donor.open_at G e w tape seed base g n _ setup geo fee root trace length tip);intros J f move R S T W small cs pt op.
 rewrite Packet.moved;pose proof(move _ setup)as st;rewrite CutBranches.setup_ren in st.
 pose proof(move _ fee)as bounds;rewrite Fees.moved in bounds.
 pose proof(move _ body)as old;rewrite fact_rename in old.
 pose(bill:=Reserve.at_schedule J _ _ (and_left _ _ _ bounds)).
 pose(price:=transitive _ _ _ _ (fst(Board.prices J(rn f(e 1))))bill).
 pose(scopefee:=snd(fst(Visible.fees J(Board.output(rn f(e 1)))))).
 eapply(build J(act f e)(act f w)(rn f n)(rn f t)_ S _ T cs pt).
 - exact(and_left _ _ _(and_left _ _ _ st)).
 - apply reflexive.
 - eapply transitive;[exact scopefee|]. eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact price|].
   eapply transitive;[|exact(and_left _ _ _(and_right _ _ _ bounds))];apply ArithmeticTermTowerBounds.height_monotone;lia.
 - exact price.
 - exact(move _ cutoff).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (ArithmeticAdditionCancellation.extend_right _ _ _)small cs op).
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (Board.old_room _ _)(and_left _ _ _(and_right _ _ _ st))cs old).

Qed.
Print Assumptions select.
