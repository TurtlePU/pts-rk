(** A physical callee that returns a lambda supplies the strict argument
    rank of the generated call directly on the original source rule. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticEquality
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticTypedSourceImages
 ArithmeticSourceBinderOffsets ArithmeticSelectedSourceHistories ArithmeticParallelPassBounds ArithmeticNormalizedApplicationOrigin ArithmeticCapturedIntermediate ArithmeticSourceBetaCommonRoom
 ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticNeutralSpineHistoryGrade ArithmeticTypedProductGrades ArithmeticCapturedLowerEntry ArithmeticCapturedLiteralEntry
 ArithmeticSourceModelWitnesses ArithmeticBinaryConstructors ArithmeticDiscreteOrder ArithmeticSourceTypedEndpoint.
Module ArithmeticCapturedPhysicalRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation bounds:=ArithmeticTypedProductGrades.bounds.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation goal:=ArithmeticSourceTypedEndpoint.typed.
Local Opaque ArithmeticTermTowerBounds.iterate.
Theorem literal G e a b c r d i k w p wa wc wt wx v q j h u z Q f arg q0 F I A B ca av cb bv s dc du aa body
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))
 (place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (src:derives G (parts (at_model w)(Succ(p 2))(xt(p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (N:derives G (nf Q (p 2) F))(L:derives G (Eq F(lam aa body))):derives G (bounds av bv (p 12)).
Proof.
 pose proof (ArithmeticSourceBinderOffsets.beta_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as dom.
 destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [mp mz inc sp np rs nr depth ctx].
 destruct O as [[tr o bg rr da cod dt dx] guard L0 F0 H K].
 assert (n0:derives G (nf (at_model w)(Succ(p 2))(wt 7))) by (eapply ArithmeticTypedSourceImages.normal_value;eapply ArithmeticTypedSourceImages.subject;exact dt).
 assert (n1:derives G (nf (at_model w)(Succ(p 2))(app f arg))) by (eapply ArithmeticFactTransport.transport;[|exact n0];repeat first [split|exact E|apply eq_reflexivity|exact tt]).
 destruct place as [m fromC toC sx nx bs bn w0 st].
 eapply (ArithmeticNeutralSpineHistoryGrade.physical G (at_model w) Q v q0 (p 2)(p 3)(wa 7)(wx 7)(p 11)(p 12) f arg (wc 7) A B ca av cb bv s dc du F I aa body mp m fromC dom src n1 N L HF P0 sp np depth).
 all:eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone 1100 3413);lia|assumption].
Qed.
Definition future G e a b c r d i k w p wa wc wt wx v q j h u z Q f arg q0 F I A B ca av cb bv s dc du
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))
 (place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (src:derives G (parts (at_model w)(Succ(p 2))(xt(p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (N:derives G (nf Q (p 2) F)) J g aa body (m:ArithmeticSourceModelWitnesses.extends G J g)
 (eq:derives J (Eq (rename_term g F)(lam aa body))):
 derives J (bounds (rename_term g av)(rename_term g bv)(rename_term g(p 12))).
Proof.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as next.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ m place) as where0;rewrite !at_model_rename in where0.
 pose proof (m _ E) as e0;cbn [rename_formula] in e0;rewrite ArithmeticBinaryConstructors.binary_rename in e0.
 pose proof (m _ P0) as p0;rewrite ArithmeticParallelPassBounds.ready_rename in p0.
 pose proof (m _ HF) as f0;rewrite ArithmeticSelectedSourceHistories.seen_ren in f0.
 pose proof (m _ src) as sour;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in sour.
 pose proof (m _ N) as norm;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in norm.
 eapply (literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rename_parameters g Q)(rename_term g f)(rename_term g arg) _ (rename_term g F) _ _ _ _ _ _ _ _ _ _ aa body next e0 p0 f0 where0 sour norm eq).
Qed.
End ArithmeticCapturedPhysicalRank.
Print Assumptions ArithmeticCapturedPhysicalRank.literal.
Print Assumptions ArithmeticCapturedPhysicalRank.future.
