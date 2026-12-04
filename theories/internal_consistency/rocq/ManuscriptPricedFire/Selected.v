(** Pay the exposed leaf from the generated product comparison.
    The input prices here are the child induction tickets in Frame.input. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPositiveRouting Require Settings.
From ManuscriptPricedGeneration Require Domain State Result.
From ManuscriptHitPricedStart Require Endpoint.
From ManuscriptPricedReturn Require Heights AtApplication.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptPricedPrincipal Require LeafReturn Prices Witness.
From ManuscriptPricedFire Require Frame Exposure Bills.
From ManuscriptHitCommon Require Receiver Edge.
From ManuscriptReachSetup Require Models.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation Q := Double.ceiling.
Definition argkey (a t d v:env):=Domain.key(a 5)(d 0)(t 12)(v 6).
Definition packet e a t d W H K v:=Exposure.rows e a t d W H K (AtApplication.pool e a) v.
Lemma packet_ren e a t d W H K v f:rename_formula f(packet e a t d W H K v)=
 packet(act f e)(act f a)(act f t)(act f d)(rn f W)(rn f H)(rn f K)(act f v).
Proof. unfold packet,Exposure.rows;rewrite <-!Result.exact_fields,RoundLogic.call_ren;reflexivity. Qed.

Local Ltac row h i :=
 lazymatch i with
 | O => exact(and_left _ _ _ h)
 | S ?j => let tail:=constr:(and_right _ _ _ h) in row tail j
 end.
Definition body e a t d W H K v (G:list formula)(p:derives G(packet e a t d W H K v)):=
 and_left _ _ _ p.

Theorem leaf G e a t d W P H K v kind tail (s:Frame.input G e a t)(head:Exposure.exposed G t d)
 (world:Receiver.worlds G W P H K)(generated:derives G(packet e a t d W H K v))
 (shape:derives G(Eq(v 3)(unary(Leaves.tag kind)tail))):
 derives G(AtApplication.result e a (t 6)(t 7)).
Proof.
 pose(z:=AtApplication.pool e a);pose(unit:=Heights.unit G(e 20)(a 9)(a 10)).
 assert(fam:Witness.edge G W P W H (Succ(a 0))(v 0)(a 6)(v 7)(v 8)(v 9)).
 { constructor;[exact(Models.raw world)|exact(Models.six world)|].
   apply and_intro;[row generated 14|apply and_intro;[row generated 15|row generated 16]]. }
 assert(op:Witness.edge G(e 2)(e 3)(e 6)(e 7)(a 0)(a 8)(t 4)(t 13)(t 14)(t 15)).
 { constructor;[exact(Settings.raw _ _ (Frame.models s))|exact(Settings.dest_typing _ _ (Frame.models s))|exact(Frame.path s)]. }
 pose(cap:=Frame.prices _ _ _ _ s).
 assert(base:derives G(Le(Q z)(Q(Prices.input z)))).
 { apply Double.mono;eapply Bills.widen;[|apply Heights.start];lia. }
 eapply(LeafReturn.derive G e a(t 0)(t 1)(t 2)(t 3)(t 4)(t 5)(t 6)(t 7)(t 8)(t 9)(t 10)
   W P W H W K (d 0)(v 1)(v 3)(d 1)(d 4)(v 0)(v 2)(argkey a t d v)(SubjectTags.grades(d 2)(d 3))kind tail
   W P W H (e 2)(e 3)(e 6)(e 7)(v 7)(v 8)(v 9)(t 13)(t 14)(t 15)
   (Frame.models s)(Frame.funding s)(Frame.fired s)world).
 - row generated 0.
 - row generated 1.
 - exact(Exposure.full head).
 - exact(Exposure.marks head).
 - apply symmetry;row generated 5.
 - exact shape.
 - exact fam.
 - exact op.
 - eapply transitive;[row generated 8|apply Double.mono;eapply Bills.widen;[|apply Bills.operand,unit];lia].
 - eapply transitive;[row generated 7|exact base].
 - eapply transitive;[row generated 17|exact base].
 - eapply transitive;[row generated 10|apply Double.mono;eapply Bills.widen;[|apply Bills.compared,unit];lia].
 - eapply transitive;[exact(Endpoint.member _ _ (Endpoint.data a(t 2)(t 4)(t 11)(t 12)Zero(t 15)) 23 _ eq_refl cap)|exact base].
Qed.
Print Assumptions leaf.
