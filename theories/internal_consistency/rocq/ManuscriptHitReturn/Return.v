(** Dependent contraction at the caller's classifier in a chosen receiver. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptFiringDomain Require Operand.
From ManuscriptReachSetup Require Models.
From ManuscriptReachComputation Require Computation.
From ManuscriptHitDeletion Require Endpoint Fields Principal.
From ManuscriptHitCommon Require Receiver Edge.
From ManuscriptHitReturn Require Price Donor.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation cut:=Computation.cut.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition width:=Price.width.
Definition width_ren:=Price.width_ren.

Theorem from_paths G W R V H L K a x y oldU D Y U P X M
 (source:Models.models G W R V H L K)
 (body:derives G(Computation.old_body V H L K a))(operand:derives G(Computation.old_operand V H L K a))
 (subject:derives G(cut W R(a 11)(a 6)x))(marks:derives G(cut W R(a 12)(a 7)y))
 (classifier:derives G(cut W R oldU D Y))
 (bodies:derives G(Edge.path V H(Succ(a 0))(a 8)D))(operands:derives G(Edge.path V H(a 0)(a 11)oldU))
 (dest:Receiver.worlds G U P X M)(room:derives G(Le(width W V L)U)):
 derives G(Operand.held U X M(a 0)(a 1)(a 2)x y Y(a 9)).
Proof.
 eapply(Endpoint.from_pairs G W R V H L K a W R x y _ source body operand
  (Models.raw source) subject marks).
 intros J f m R' H' K' S q T receipt;rewrite Operand.held_ren.
 destruct(Fields.read_fields receipt)as [[[del pair] family] trace].
 pose proof(m _ classifier)as target;rewrite Principal.cut_ren in target.
 pose proof(m _ bodies)as bc;pose proof(m _ operands)as uv;rewrite Edge.path_ren in bc,uv.
 pose proof(m _ room)as fee;cbn [rename_formula]in fee;rewrite width_ren in fee.
 eapply Donor.receive;[exact(Models.move _ _ _ _ _ _ _ _ _ m source)|exact del|
 exact(Models.move _ _ _ _ _ _ _ _ _ m dest)|apply Price.old|apply Price.principal|
 exact fee|exact pair|exact family|exact target|exact bc|exact uv].
Qed.
Print Assumptions from_paths.
