(** Run an actual rank-two beta call when its consumed operand has grade at
    most one. The body and its classifier are total in the prescribed worker. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticFusedOuterApplication
 ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterRootIdentity ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame
 ArithmeticFusedContractedPriceOrigins ArithmeticFusedContractedPriceCoordinates ArithmeticFusedContractedPriceSingle
 ArithmeticFusedContractedPriceDestination ArithmeticFusedHigherReturnValue ArithmeticFusedHigherReturnCost ArithmeticFusedHigherReturnAtRoot
 ArithmeticSourceBinderOffsets ArithmeticBinaryConstructors.
Module ArithmeticFusedHigherRankTwoReturn.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation one:=(Succ Zero).
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters. Local Abbreviation work:=ArithmeticFusedOuterSourceSelect.work.
Local Abbreviation arg:=ArithmeticSourceBinderOffsets.input. Local Abbreviation room:=ArithmeticFusedHigherReturnCost.room.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Lemma estimate_ren v f:rn f (ArithmeticFusedHigherReturnCost.output v)=ArithmeticFusedHigherReturnCost.output (rn f v).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Definition run G P N n D A U a av t C c v (mp:derives G (conditions P))(rn0:derives G (room N v))
 (bs:derives G (Le (syntax_bound P) v))(bn:derives G (Le (normal_bound P) v))
 (original:derives G (arg P n D U A a av))(grade:derives G (Le av one))(rows:derives G (work true P n D A t C c)):
 derives G (ArithmeticFusedHigherReturnValue.result N (ArithmeticFusedHigherReturnCost.output v) one n D A t C U c).
Proof.
 pose (orig:=ArithmeticFusedContractedPriceOrigins.fields G P n D A U a av v original bs bn).
 eapply (ArithmeticFusedOuterSourceSelect.run ArithmeticFusedOuterApplication.physical true G P n D A U a av Zero t C c);
 [exact mp|exact original|exact grade|exact rows|].
 intros J f R V IR IV IT IU IA tags move H setup L g next I bound id0 M h step W maps tabs R1 N1 q V1 Z E s price paid out.
 pose proof (move _ orig) as o1;rewrite ArithmeticFusedContractedPriceCoordinates.source_ren in o1.
 pose proof (next _ o1) as o2;rewrite ArithmeticFusedContractedPriceCoordinates.source_ren in o2.
 pose proof (step _ o2) as o3;rewrite ArithmeticFusedContractedPriceCoordinates.source_ren in o3.
 pose (pair:=ArithmeticFusedContractedPriceSingle.pay J (rn f v)(rename_parameters f P) R V IR IV IT IU IA tags ltac:(field o1) ltac:(field o1)).
 pose proof (next _ (and_left _ _ _ pair)) as y2;rewrite ArithmeticFusedContractedPriceDestination.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in y2.
 pose proof (step _ y2) as y3;rewrite ArithmeticFusedContractedPriceDestination.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in y3.
 pose proof (next _ (and_right _ _ _ pair)) as d2;rewrite ArithmeticFusedContractedPriceDestination.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in d2.
 pose proof (step _ d2) as d3;rewrite ArithmeticFusedContractedPriceDestination.bounds_ren,ArithmeticTermTowerBounds.iterate_rename in d3.
 pose proof (next _ setup) as m2;rewrite ArithmeticTypedSingleSetup.conditions_rename in m2.
 pose proof (step _ m2) as m3;rewrite ArithmeticTypedSingleSetup.conditions_rename in m3.
 pose proof (move _ original) as a1;rewrite ArithmeticSourceBinderOffsets.input_ren in a1.
 pose proof (next _ a1) as a2;rewrite ArithmeticSourceBinderOffsets.input_ren in a2.
 pose (f2:=ArithmeticFusedOuterRootIdentity.frame_at L (single g H)(rn g(rn f n))(rn g(rn f D))(rn g(rn f A))
 (rn g(rn f U))(rn g(rn f a))(rn g(rn f av)) I m2 a2 (next _ (move _ grade)) id0).
 pose proof (step _ f2) as f3;rewrite ArithmeticTypedSingleFrame.frame_rename in f3.
 pose (c2:=ArithmeticFusedContractedPriceCoordinates.paid L _ _ _ _ _ _ _ o2 bound).
 pose proof (step _ c2) as c3;rewrite ArithmeticFusedContractedPriceDestination.coords_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticBinaryConstructors.binary_rename in c3.
 pose proof (move _ rows) as w1;rewrite ArithmeticFusedOuterSourceSelect.work_ren in w1.
 pose proof (next _ w1) as w2;rewrite ArithmeticFusedOuterSourceSelect.work_ren in w2.
 pose proof (step _ w2) as w3;rewrite ArithmeticFusedOuterSourceSelect.work_ren in w3.
 pose proof (move _ rn0) as r1;rewrite ArithmeticFusedHigherReturnCost.room_ren in r1.
 pose proof (next _ r1) as r2;rewrite ArithmeticFusedHigherReturnCost.room_ren in r2.
 pose proof (step _ r2) as r3;rewrite ArithmeticFusedHigherReturnCost.room_ren in r3.
 rewrite !ArithmeticFusedHigherReturnValue.result_ren,!estimate_ren.
 eapply (ArithmeticFusedHigherReturnAtRoot.collect M (single h (single g H)));[exact m3|exact f3|exact w3|exact o3|exact y3|exact d3|
 exact c3|exact r3|exact price|exact paid|exact out].
Defined.
End ArithmeticFusedHigherRankTwoReturn.
Print Assumptions ArithmeticFusedHigherRankTwoReturn.run.
