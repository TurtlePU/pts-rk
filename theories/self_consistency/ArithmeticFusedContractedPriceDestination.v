(** Compose both checked tower bounds at the literal observed source digit.
    The terminal 10,000 levels belong to the source rule's own reserve. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticFusedOuterRootSelect ArithmeticFusedOuterRootOutput
 ArithmeticFusedOuterRootPriceAdmission ArithmeticFusedOuterRootPriceStart ArithmeticFusedOuterRootNames ArithmeticFusedFutureFrameEntries
 ArithmeticTypedSingleSetup ArithmeticFusedOuterSourceCases ArithmeticFusedContractedPriceSingle ArithmeticFusedContractedPriceCoordinates ArithmeticFusedContractedPriceOrigins
 ArithmeticFusedFutureBinderChoice ArithmeticFusedFutureObserverChoice ArithmeticFusedFutureTyping ArithmeticCheckerProgram ArithmeticBinaryConstructors.
Module ArithmeticFusedContractedPriceDestination.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term. Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation bounds:=ArithmeticFusedContractedPriceSingle.bounds. Local Abbreviation coords:=ArithmeticFusedContractedPriceCoordinates.coordinates.
Local Abbreviation cost:=ArithmeticFusedOuterSourceCases.price_only. Local Abbreviation root:=ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation priced:=ArithmeticFusedOuterRootSelect.priced. Local Abbreviation selected:=ArithmeticFusedOuterRootOutput.selected.
Local Abbreviation issue:=ArithmeticFusedOuterSourceCases.issue. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation single:=ArithmeticTypedSingleSetup.rename_parameters.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Lemma bounds_ren P B f:rename_formula f (bounds P B)=bounds (rename_parameters f P)(rn f B).
Proof. reflexivity. Qed.
Lemma coords_ren n D A E e B f:rename_formula f (coords n D A E e B)=coords (rn f n)(rn f D)(rn f A)(rn f E)(rn f e)(rn f B).
Proof. reflexivity. Qed.
Definition convert G X P (h:derives G (bounds P X)):ArithmeticFusedOuterRootPriceStart.model G X P.
Proof. constructor;field h. Defined.
Definition high_model G s (sel:derives G (selected s)):derives G (conditions (interpretation s)).
Proof.
 pose (chosen:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ sel))).
 pose (interp:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ chosen))).
 exact (and_left _ _ _ (and_right _ _ _ interp)).
Defined.
Definition at_root G H Q n D A E W maps tabs R N q V Z v
 (mq:derives G (conditions Q))
 (young:derives G (bounds (ArithmeticTypedSingleSetup.new_source H)(tower 1000 v)))
 (dest:derives G (bounds (ArithmeticTypedSingleSetup.target H)(tower 1000 v)))
 (coordinates:derives G (coords n D A E Zero (tower 1000 v)))
 (terminal:derives G (And (Le (tower 10000 v)(syntax_bound Q))(Le (tower 10000 v)(normal_bound Q))))
 (price:priced (root H n D A E Zero W maps tabs R N q V Z))
 (sel:derives G (selected (root H n D A E Zero W maps tabs R N q V Z))):
 derives G (inc (interpretation (root H n D A E Zero W maps tabs R N q V Z)) Q).
Proof.
 pose proof (ArithmeticFusedOuterRootPriceAdmission.pay G (tower 1000 v) H n D A E Zero
 (convert _ _ _ young)(convert _ _ _ dest) ltac:(field coordinates) ltac:(field coordinates) ltac:(field coordinates)
 ltac:(field coordinates) ltac:(field coordinates) W maps tabs R N q V Z price) as paid.
 change (tower 10000 v) with (tower (9000+1000) v) in terminal;rewrite ArithmeticTermTowerBounds.iterate_add in terminal.
 apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact (high_model _ _ sel)|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mq|apply and_intro]];
 eapply transitive;[exact (and_left _ _ _ paid)|exact (and_left _ _ _ terminal)|exact (and_right _ _ _ paid)|exact (and_right _ _ _ terminal)].
Defined.
Definition covered G P Q q n D A U t B v (mq:derives G (conditions Q))
 (fuel:derives G (ArithmeticFusedContractedPriceOrigins.result 10000 P Q n D A U v)):issue cost G P Q q n D A U Zero t B.
Proof.
 intros J f R V IR IV IT IU IA tags move H setup L g next I bound id0 M h step W maps tabs R1 N cuts V1 Z E s priced0 sel.
 pose proof (move _ fuel) as p1;rewrite ArithmeticFusedContractedPriceOrigins.result_ren in p1.
 pose (src:=and_left _ _ _ p1).
 pose (pair:=ArithmeticFusedContractedPriceSingle.pay J (rn f v)(rename_parameters f P) R V IR IV IT IU IA tags ltac:(field src) ltac:(field src)).
 pose proof (next _ (and_left _ _ _ pair)) as y2;rewrite bounds_ren,ArithmeticTermTowerBounds.iterate_rename in y2.
 pose proof (step _ y2) as y3;rewrite bounds_ren,ArithmeticTermTowerBounds.iterate_rename in y3.
 pose proof (next _ (and_right _ _ _ pair)) as d2;rewrite bounds_ren,ArithmeticTermTowerBounds.iterate_rename in d2.
 pose proof (step _ d2) as d3;rewrite bounds_ren,ArithmeticTermTowerBounds.iterate_rename in d3.
 pose proof (next _ p1) as p2;rewrite ArithmeticFusedContractedPriceOrigins.result_ren in p2.
 pose proof (step _ p2) as p3;rewrite ArithmeticFusedContractedPriceOrigins.result_ren in p3.
 pose (c2:=ArithmeticFusedContractedPriceCoordinates.paid L _ _ _ _ _ _ _ (and_left _ _ _ p2) bound).
 pose proof (step _ c2) as c3;rewrite coords_ren,ArithmeticTermTowerBounds.iterate_rename,ArithmeticBinaryConstructors.binary_rename in c3.
 pose proof (move _ mq) as m1;rewrite conditions_rename in m1;pose proof (next _ m1) as m2;rewrite conditions_rename in m2;
 pose proof (step _ m2) as m3;rewrite conditions_rename in m3.
 eapply (at_root M (single h (single g H)));[exact m3|exact y3|exact d3|exact c3|exact (and_right _ _ _ p3)|exact priced0|exact sel].
Defined.
End ArithmeticFusedContractedPriceDestination.
Print Assumptions ArithmeticFusedContractedPriceDestination.covered.
