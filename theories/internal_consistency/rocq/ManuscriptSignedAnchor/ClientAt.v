(** Install the signed proof from the comparison phase in the prescribed
    typing receiver. The source branch supplies both measured endpoint
    typings; their keys may be larger than the equality key. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Query Fold Clock Client.
From ManuscriptSignedAnchor Require Entry Walk.
From ManuscriptFinalConv Require Evidence Replay.
From ManuscriptWholePair Require Schema.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticDigitBounds ArithmeticTypedSourceApplicationRules ArithmeticPairDeductions
 ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation t:=Query.trace.
Local Arguments Replay.receiver {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.six {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.tree {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.equality_cap {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.typing_cap {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.digit {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.decoded {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.raw_room {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.six_room {G t p q z d C n X Y u W R V H}.
Theorem service (cases:Walk.handlers):Entry.service.
Proof.
 intros G trace tags p q z d C n X Y u W R V H A B i j trace_world s located L R0.
 pose(e:=Client.install trace tags W R V H).
 assert(w:Fold.world G e)by(exact(Fold.World G e eq_refl eq_refl trace_world(Replay.receiver s)(Replay.six s))).
 pose(orig:=Replay.tree s).
 pose(data:=Walk.run cases G e p(ej d C X Y(unary TSort u))w orig located).
 eapply(Clock.before_typing G trace p q 0 z _ ltac:(lia)(Agreement.entry _ _ _ trace_world)(Replay.equality_cap s)
   (Replay.typing_cap s)(Replay.digit s));intros J f m y stage room;rewrite Evidence.moved.
 pose proof(m _ orig)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tr.
 pose proof(m _ (Replay.decoded s))as dn;rewrite fact_rename in dn.
 pose proof data as result;rewrite <-Query.value in result;pose proof(m _ result)as rec.
 rewrite ArithmeticSourcePremiseInduction.result_rename,Query.value,ArithmeticTypedSourceApplicationRules.ej_rename in rec.
 eapply Client.widen;[|exact room].
 eapply(Client.at_stage J(act f e)(rn f p)(rn f d)(rn f C)(rn f X)(rn f Y)(rn f(unary TSort u))(rn f n)(rn f A)(rn f B)y tr dn).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m(Client.chosen _ _ _ _ _ _ _ _ L)).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m(Client.chosen _ _ _ _ _ _ _ _ R0)).
 - exact(m _ (Replay.equality_cap s)).
 - exact stage.
 - exact(transitive _ _ _ _ room(m _ (Replay.raw_room s))).
 - exact(transitive _ _ _ _ room(m _ (Replay.six_room s))).
 - exact rec.
Qed.
Print Assumptions service.
