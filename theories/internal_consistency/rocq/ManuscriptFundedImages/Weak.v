(** Offset the term and read scope at the increased depth from the same offset row. *)
From Stdlib Require Import List.
From ManuscriptFundedImages Require Packet.
From ManuscriptCutOffset Require Bank Actions Allocate Hidden Mixed.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptFundedSource Require Bill Fees.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionCarrier ArithmeticOffsetSubstitutionSetup
 ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticScopeCarrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sc W R n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation ready:=ArithmeticOffsetSubstitutionSetup.conditions.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma scope G e v n k d t y (bank:derives G(ready(Actions.small e v)))(table:derives G(Actions.physical e))
 (amp:derives G(Le d(e 1)))(kn:derives G(Le k n))(src:derives G(model(e 1)(e 2)(Succ(e 1))))
 (old:derives G(sc(e 1)(e 2)n t))(image:derives G(CutSpine.act_term false e k d t y)):
 derives G(sc(e 5)(e 6)(Add n d)y).
Proof.
 pose(P:=Actions.small e v);pose(s:=ArithmeticOffsetSubstitutionSetup.source_model _ _ bank).
 pose(o:=ArithmeticScopeCarrier.lift_fact G(e 1)(Bank.source(e 1))(e 2)(v 0) Scope[n;t](reflexive _ _)src s old).
 pose(hi:=transitive _ _ _ _ amp (ArithmeticScopeCarrier.carrier_bound _ _ _ (reflexive G(Bank.source(e 1))))).
 pose(actual:=Actions.recover G e v n k d t y bank table hi kn o image).
 pose(scy:=ArithmeticOffsetSubstitutionCarrier.offset_scope G P n k d t y bank hi kn o actual).
 pose(room:=transitive _ _ _ _ (ArithmeticOffsetSubstitutionCarrier.raw_to_shift _ _ bank)
 (ArithmeticOffsetSubstitutionCarrier.shift_to_target _ _ bank)).
 exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ room(ArithmeticOffsetSubstitutionSetup.raw_source_model _ _ bank)
 (ArithmeticOffsetSubstitutionSetup.target_model _ _ bank)scy).
Qed.
Theorem select G e w n t
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))(fee:derives G(Fees.conditions e))
 (amp:derives G(Le(w 4)(e 1)))(kn:derives G(Le(w 5)n))(old:derives G(sc(e 1)(e 2)n t)):
 derives G(Packet.result false e w (Add n(w 4))t).
Proof.
 pose(bill:=Bill.paid _ _ geo fee);pose(src:=and_left _ _ _(and_right _ _ _ setup)).
 assert(table:derives G(Actions.physical e))by part geo.
 assert(room:derives G(Le(Bank.receiver(e 1))(e 5)))by part bill.
 assert(img:derives G(Le(Bank.images(e 1))(e 19)))by part bill.
 assert(small:derives G(Le(e 19)(e 7)))by part bill.
 eapply(Allocate.with_bank G(e 1)(e 5)(e 6)_ (and_left _ _ _(and_left _ _ _ setup))room).
 intros J f move v bank;rewrite Packet.moved.
 pose proof(move _ src)as om;rewrite model_rename in om.
 pose proof(move _ old)as o;rewrite fact_rename in o.
 pose proof(move _ table)as tb;rewrite Hidden.physical_ren in tb.
 pose proof(move _ img)as wide;cbn [rename_formula]in wide;rewrite Allocate.images_ren in wide.
 eapply(Hidden.old J(act f e)v(rn f n)(rn f(w 5))(rn f(w 4))(rn f t)_ om bank tb wide(move _ amp)(move _ kn)o).
 intros K l next y bank' price edge;rewrite Packet.moved.
 pose proof(next _ tb)as graph;rewrite Hidden.physical_ren in graph.
 pose proof(next _ om)as raw;rewrite model_rename in raw.
 change(derives J(sc(rn f(e 1))(rn f(e 2))(rn f n)(rn f t)))in o.
 pose proof(next _ o)as source;rewrite fact_rename in source.
 pose proof(next _ wide)as output;cbn [rename_formula]in output;rewrite Allocate.images_ren in output.
 apply(Packet.put _ false _ _ _ _ y);[exact(transitive _ _ _ _ price(transitive _ _ _ _ output(next _ (move _ small))))|exact edge|].
 exact(scope K(act l(act f e))(act l v)(rn l(rn f n))_ _ _ y bank' graph(next _ (move _ amp))(next _ (move _ kn))raw source edge).
Qed.
Print Assumptions select.
