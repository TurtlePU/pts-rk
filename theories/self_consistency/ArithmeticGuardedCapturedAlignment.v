(** Align consecutive returns at the fixed destination. A child induction
    may type the previous result there. Alternatively its original classifier
    substitution and readback can identify the very same computed product. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingFunctionality ArithmeticReadbackFunctionality ArithmeticSubstitutionFunctionality ArithmeticFactTransport ArithmeticTypedSourceTransfer
 ArithmeticCapturedIntermediate ArithmeticCapturedLowerEntry ArithmeticGuardedCapturedStream ArithmeticGuardedReturnOccurrence ArithmeticGuardedStreamStart
 ArithmeticNeutralClassifierReadback ArithmeticNeutralLiteralEndpoint ArithmeticTypedSourcePackets ArithmeticCapturedSourceApplication ArithmeticCapturedLiteralEntry
 ArithmeticBinaryConstructors ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticDomainSyntax.
Module ArithmeticGuardedCapturedAlignment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation pair Q:=(ArithmeticNeutralClassifierReadback.pair (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation receipt Q:=(ArithmeticNeutralClassifierReadback.receipt (syntax_bound Q)(syntax_table Q)(normal_bound Q)(normal_table Q)).
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller. Local Abbreviation typing:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation room:=ArithmeticCapturedIntermediate.room.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren. Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation cont:=ArithmeticGuardedCapturedStream.continuation.
Local Abbreviation cap:=ArithmeticGuardedCapturedStream.cap.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Definition same_room G P Q Z v (pl:room G P Q Z v):room G Q Q Z v.
Proof. destruct pl as [mq _ tail a b c d e f];constructor;first [assumption|exact (ArithmeticGuardedReturnOccurrence.same_model _ _ mq)]. Defined.
Definition by_typing G Q Z n D F T V A B z ca cb (qz:derives G (inc Q Z))
 (old:derives G (typing Z n D F T))(next:derives G (kids Q n D F V A B z ca cb)):derives G (Eq T (pi A B)).
Proof.
 pose (mz:=and_left _ _ _ (and_right _ _ _ qz)).
 eapply ArithmeticTypingFunctionality.type_unique;[exact (and_left _ _ _ mz)|exact (and_right _ _ _ mz)|exact old|
 exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.Typing _ qz (and_left _ _ _ (and_left _ _ _ next))) ].
Defined.
Definition by_pair G Q Z n U T a x h b y d (qz:derives G (inc Q Z))
 (old:derives G (pair Q n U T a x h))(exposed:derives G (pair Z n U T b y d)):derives G (Eq a b).
Proof.
 pose (mz:=and_left _ _ _ (and_right _ _ _ qz)). pose (ms:=and_left _ _ _ mz). pose (mn:=and_right _ _ _ mz).
 pose (s0:=ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ qz (and_left _ _ _ old)).
 pose (r0:=ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ qz (and_right _ _ _ old)).
 pose (same:=ArithmeticSubstitutionFunctionality.substitution_unique _ _ _ _ _ _ _ _ ms s0 (and_left _ _ _ exposed)).
 eapply (ArithmeticReadbackFunctionality.readback_unique G true _ _ _ _ n y h d a b ms mn);[|exact (and_right _ _ _ exposed)].
 eapply ArithmeticFactTransport.transport;[|exact r0];repeat first [split|exact tt|exact same|apply eq_reflexivity].
Defined.
Definition exposed G Q Z n U T a x h product (qz:derives G (inc Q Z))(old:derives G (pair Q n U T a x h))
 (actual:derives G (receipt Z n U T product)):derives G (Eq a product).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact actual|]. intros J f y d m su rd;cbn [rename_formula].
 pose proof (m _ qz) as iq;rewrite ArithmeticTypedSourceTransfer.includes_rename in iq.
 pose proof (m _ old) as ow;rewrite ArithmeticNeutralClassifierReadback.pair_ren in ow.
 exact (by_pair _ _ _ _ _ _ _ _ _ _ _ _ iq ow (and_intro _ _ _ su rd)).
Defined.
Definition at_product G P Q Z v s body raw h y d k V u z A B ca av cb bv b ann t X (pl:room G P Q Z v)
 (old:derives G (row P s body raw h y d))(aligned:derives G (Eq (s 6)(pi A B)))
 (five:derives G (kids Q (s 0)(s 1)(s 5)V A B z ca cb))(input:derives G (Eq (s 5)(lam A b)))(out:derives G (Eq u (lam ann t)))
 (saved:derives G (ArithmeticCapturedLowerEntry.bounded_rows Q v (ArithmeticCapturedLiteralEntry.slots (s 0)(s 1) V A B u z ca av cb bv) b))
 (go:cont G k (s 10)(s 0)(s 1) V u z (cap v) X):derives G X.
Proof.
 eapply (ArithmeticGuardedCapturedStream.receipt G Q Q Z s body raw h y d k v V u z A B ca av cb bv b ann t X);[exact (same_room _ _ _ _ _ pl)|
 exact (ArithmeticGuardedStreamStart.transfer _ _ _ _ _ _ _ _ _ (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ pl) old)| |exact five|exact input|exact out|exact saved|exact go].
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_left _ _ _ five))];repeat first [split|exact tt|apply symmetry;exact aligned|apply eq_reflexivity].
Defined.
Definition from_destination G P Z s body raw h classifier d k v V u z grade ann t X
 (old:derives G (row P s body raw h classifier d))(previous:derives G (typing Z (s 0)(s 1)(s 5)(s 6)))
 (returned:derives G (Eq u (lam ann t)))(go:cont G k (s 10)(s 0)(s 1) V u z (cap v) X):
 ArithmeticCapturedSourceApplication.detailed G P Z v (s 0)(s 1)(s 5) V u z grade X.
Proof.
 intros J f Q A B ca av cb bv b m pl gc shape children saved.
 pose proof (m _ old) as rr;rewrite ArithmeticCapturedLowerEntry.row_ren in rr.
 pose proof (m _ previous) as pr;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in pr.
 pose proof (m _ returned) as out;cbn [rename_formula] in out;rewrite ArithmeticBinaryConstructors.binary_rename in out.
 pose proof (ArithmeticGuardedCapturedStream.raise_cont _ _ _ _ _ _ _ _ _ _ _ _ m go) as keep;rewrite ArithmeticGuardedCapturedStream.cap_ren in keep.
 exact (at_product J (rename_parameters f P) Q (rename_parameters f Z) (rn f v) (act f s)
 (rn f body)(rn f raw)(rn f h)(rn f classifier)(rn f d)(rn f k)(rn f V)(rn f u)(rn f z) A B ca av cb bv b (rn f ann)(rn f t) _
 pl rr (by_typing _ _ _ _ _ _ _ _ _ _ _ _ _ (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ pl) pr children) children shape out saved keep).
Defined.
End ArithmeticGuardedCapturedAlignment.
Print Assumptions ArithmeticGuardedCapturedAlignment.exposed.
Print Assumptions ArithmeticGuardedCapturedAlignment.from_destination.
