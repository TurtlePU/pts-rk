(** Initialize the whole certificate from one accepted beta-return row.
    The intermediate model accepts the old row and both of its histories.
    Its own storage reserve bounds the exact two table codes recorded here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticDiscreteOrder ArithmeticTypedSourceTransfer ArithmeticCapturedLowerEntry
 ArithmeticCapturedIntermediate ArithmeticGuardedStreamFrame ArithmeticGuardedStreamReserve ArithmeticGuardedStreamCertificate ArithmeticGuardedCapturedStream
 ArithmeticGuardedReturnStream ArithmeticHereditaryNormalSetup ArithmeticFusedCompactVariableOrigin ArithmeticNeutralClassifierReadback ArithmeticBoundedDigits
 ArithmeticNormalHistoryConstructors ArithmeticTableAppend ArithmeticTypingRowDescent ArithmeticGuardedPlateauDescent.
Module ArithmeticGuardedStreamStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticGuardedReturnStream.ArithmeticGuardedReturnStream.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation cap:=ArithmeticGuardedCapturedStream.cap.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation pair P:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound P)(syntax_table P)(normal_bound P)(normal_table P)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition transfer G P Q s b x h y d (inc:derives G (ArithmeticTypedSourceTransfer.includes P Q))
 (previous:derives G (row P s b x h y d)):derives G (row Q s b x h y d).
Proof.
 assert (tp:forall n D t A,derives G (typed P n D t A)->derives G (typed Q n D t A)).
 { intros n D t A z;apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ inc (and_left _ _ _ z))|
 exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc (and_right _ _ _ z))]. }
 assert (rw:forall n a t z x0 h0,derives G (pair P n a t z x0 h0)->derives G (pair Q n a t z x0 h0)).
 { intros n a t z x0 h0 H;apply and_intro;[exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ inc (and_left _ _ _ H))|
 exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ inc (and_right _ _ _ H))]. }
 unfold row;repeat first [apply tp;field previous|apply rw;field previous|
 eapply (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Normal _ inc);field previous|
 eapply (ArithmeticTypedSourceTransfer.numeric _ _ _ Natural _ inc);field previous|apply and_intro].
Defined.
Definition digit w t:=ArithmeticTableAppend.append Zero w Zero t.
Definition first G w t (fit:derives G (Le t w)):derives G (And (room (digit w t) w (Succ Zero))(dg (digit w t) w Zero t)).
Proof.
 assert (empty:derives G (room Zero w Zero)) by (eapply right_equality;[apply symmetry,ArithmeticNormalHistoryConstructors.zero_power|apply reflexive]).
 assert (width0:derives G (Le (Succ t)(Exp w))) by (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact fit|apply ArithmeticExponentLaws.lower]).
 apply and_intro;[apply ArithmeticTableAppend.append_range|apply ArithmeticTableAppend.append_digit];assumption.
Defined.
Section Physical.
Context (G:list formula) (P Q Z:parameters) (v:term)(s:nat->term)(b x h y d:term)
 (place:ArithmeticCapturedIntermediate.room G P Q Z v) (old:derives G (row P s b x h y d)).
Let Qrow:=transfer _ _ _ _ _ _ _ _ _ (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ place) old.
Let limit:=cap v. Let w:=width (Succ limit) (s 10).
Definition history c:=match c with Count=>Zero|Grade=>s 10|SourceRow=>low Q|BodyRaw=>x|BodyTrace=>h|ClassifierRaw=>y|ClassifierTrace=>d end.
Definition frame i:=nth i (ArithmeticGuardedStreamFrame.fields Q s b) Zero.
Let stamp:=ArithmeticSuccessorDeductions.successor_monotone _ _ _ (ArithmeticCapturedIntermediate.normal_bound_paid _ _ _ _ _ place).
Definition progress0:derives G (progress (Succ limit) (s 10) Zero Zero (s 10) (low Q)).
Proof. apply begin;exact stamp. Defined.
Definition occurrence:derives G (ArithmeticTypingRowDescent.result false Q (low Q)
 (ArithmeticGuardedPlateauDescent.key (Succ(s 0))(binary GExtend (s 1)(s 3)) b (s 4))).
Proof. apply ArithmeticTypingRowDescent.from_typing;[exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ place)|
 exact (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ Qrow))))]. Defined.
Definition model_range:derives G (ArithmeticGuardedStreamFrame.model_fields Q limit).
Proof. repeat first [apply and_intro|exact (ArithmeticCapturedIntermediate.syntax_bound_paid _ _ _ _ _ place)|
 exact (ArithmeticCapturedIntermediate.normal_bound_paid _ _ _ _ _ place)|exact (ArithmeticCapturedIntermediate.storage_room _ _ _ _ _ place 0)|
 exact (ArithmeticCapturedIntermediate.storage_room _ _ _ _ _ place 1)]. Defined.
Definition location i:derives G (And (room (digit w (frame i)) w (Succ Zero))(dg (digit w (frame i)) w Zero (frame i))).
Proof. apply first;eapply transitive;[apply successor_right;exact (ArithmeticGuardedStreamFrame.row_bound _ _ _ _ _ _ _ _ _ _ model_range Qrow)|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Let gr:=ArithmeticGuardedStreamReserve.old_grade _ _ _ _ _ _ _ _ _ _ _ place old.
Definition history0 c:derives G (And (room (digit w (history c)) w (Succ Zero))(dg (digit w (history c)) w Zero (history c))).
Proof.
 assert (pair_bound:forall n a t z x0 h0,derives G (pair Q n a t z x0 h0)->derives G (And (Le x0 limit)(Le h0 limit))).
 { intros n a t z x0 h0 pr;apply and_intro;eapply transitive;[|exact (ArithmeticCapturedIntermediate.syntax_bound_paid _ _ _ _ _ place)|
 |exact (ArithmeticCapturedIntermediate.normal_bound_paid _ _ _ _ _ place)];apply ArithmeticDiscreteOrder.reflects.
 - exact (field_bound _ _ _ Substitute [Zero;a;t;x0] 3 (and_left _ _ _ pr)).
 - exact (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN) [n;x0;h0;z] 2 (and_right _ _ _ pr)). }
 pose (rx:=pair_bound (s 0)(s 2) b (s 5) x h ltac:(field Qrow)).
 pose (ry:=pair_bound (s 0)(s 2)(s 4)(s 6) y d ltac:(field Qrow)).
 apply first;eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right]. destruct c;cbn [history];
 first [apply zero|exact stamp|apply successor_right;first [exact gr|field rx|field ry]].
Defined.
Definition paid:derives G (Le (ArithmeticGuardedStreamCertificate.combined (fun c=>digit w (history c)) (fun i=>digit w (frame i)))
 (ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.iterate 4511 v)).
Proof. eapply ArithmeticGuardedStreamCertificate.paid;[exact gr|exact progress0|intro c;exact (and_left _ _ _ (history0 c))|intro i;exact (and_left _ _ _ (location i))]. Defined.
End Physical.
End ArithmeticGuardedStreamStart.
Print Assumptions ArithmeticGuardedStreamStart.occurrence.
Print Assumptions ArithmeticGuardedStreamStart.paid.
