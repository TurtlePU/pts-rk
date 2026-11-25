(** At the genuine physical root, lift both compact replacements and the
    original singleton Push into the larger worker before constructing Apply. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticTermTowerBounds ArithmeticCheckerProgram ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup
 ArithmeticTypedSingleSetup ArithmeticTypedSingleFrame ArithmeticTypedLiftOperations ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSyntax
 ArithmeticFusedOuterSourceSelect ArithmeticFusedOuterPassSingleFrame ArithmeticFusedOuterRootSelect ArithmeticFusedOuterRootOutput
 ArithmeticFusedOuterRootNames ArithmeticFusedOuterRootPriceAdmission ArithmeticFusedOuterRootPriceStart ArithmeticFusedContractedPriceSingle
 ArithmeticFusedContractedPriceCoordinates ArithmeticFusedContractedPriceDestination ArithmeticFusedFutureFrameEntries
 ArithmeticFusedHigherReturnValue ArithmeticFusedHigherReturnReady ArithmeticFusedHigherReturnCost ArithmeticTypedDestinationCarriers
 ArithmeticTypedSourceParallelEntries ArithmeticSelectedCodomainLeaves ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticFusedFutureBinderChoice.
Module ArithmeticFusedHigherReturnAtRoot.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation one:=(Succ Zero). Local Abbreviation ext:=(binary GExtend). Local Abbreviation tower:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation Hsrc:=ArithmeticTypedSingleSetup.source. Local Abbreviation root:=ArithmeticFusedOuterRootNames.physical_root.
Local Abbreviation bounds:=ArithmeticFusedContractedPriceSingle.bounds. Local Abbreviation convert:=ArithmeticFusedContractedPriceDestination.convert.
Local Abbreviation orig:=ArithmeticFusedContractedPriceCoordinates.source. Local Abbreviation coords:=ArithmeticFusedContractedPriceCoordinates.coordinates.
Local Abbreviation estimated:=ArithmeticFusedHigherReturnCost.output.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in field r].
Definition widen G v i (small:i<=10000):derives G (Le (tower i v)(tower 10000 v)).
Proof. apply ArithmeticTermTowerBounds.height_monotone;exact small. Defined.
Section Root.
Context (G:list formula) (H:ArithmeticTypedSingleSetup.parameters) (N:parameters) (n D A U a av I t C c v:term)
 (W:ArithmeticWorkerConstructionSetup.parameters) (maps:ArithmeticOffsetEnvironmentSetup.parameters) (tabs:ArithmeticFusedFutureBinderChoice.tables) (R N0:term)(q:nat->term)(V Z:term).
Let E:=ext I U. Let s:=root H n D A E Zero W maps tabs R N0 q V Z. Let K:=ArithmeticWorkerConstructionSetup.source W.
Context (mh:derives G (ArithmeticTypedSingleSetup.conditions H))
 (frame:derives G (ArithmeticTypedSingleFrame.frame H one n D A U a av I))
 (rows:derives G (ArithmeticFusedOuterSourceSelect.work true (Hsrc H) n D A t C c))
 (fields:derives G (orig (Hsrc H) n D A U v))
 (young:derives G (bounds (ArithmeticTypedSingleSetup.new_source H)(tower 1000 v)))
 (dest:derives G (bounds (ArithmeticTypedSingleSetup.target H)(tower 1000 v)))
 (rc:derives G (coords n D A E Zero (tower 1000 v)))(room:derives G (ArithmeticFusedHigherReturnCost.room N v))
 (price:ArithmeticFusedOuterRootSelect.priced s)(selected:derives G (ArithmeticFusedOuterRootOutput.selected s)).
Definition prepared:derives G (ArithmeticFusedHigherReturnReady.ready K (interpretation s) N (estimated v) n A t C U E).
Proof.
 pose (low:=ArithmeticFusedOuterRootPriceAdmission.low G (tower 1000 v) H n E Zero (convert _ _ _ young)(convert _ _ _ dest)
 ltac:(field rc) ltac:(field rc) ltac:(field rc) W R N0 q V Z price).
 pose proof (ArithmeticFusedOuterRootPriceStart.syntax0 low) as ks. pose proof (ArithmeticFusedOuterRootPriceStart.worker0 low) as kw.
 fold K in ks,kw. rewrite <-ArithmeticTermTowerBounds.iterate_add in ks,kw.
 assert (cut0:derives G (Le (tower 1000 v)(tower 10000 v))) by (apply widen,Nat.leb_le;vm_compute;reflexivity).
 assert (cut1:derives G (Le (estimated v)(tower 10000 v))) by (apply widen,Nat.leb_le;vm_compute;reflexivity).
 pose (fund:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ selected))).
 pose (mk:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ fund))).
 pose (seed:=ArithmeticFusedOuterPassSingleFrame.physical G H n D A U a av I t C mh frame ltac:(field rows)).
 pose (ms:=ArithmeticTypedSingleSetup.models G H mh).
 pose (to_s:=ArithmeticTypedLiftOperations.old_syntax_cover _ _ ms). pose (to_w:=ArithmeticTypedLiftOperations.old_worker_cover _ _ ms).
 assert (nk:derives G (Le (syntax_bound K)(syntax_bound N))) by (eapply transitive;[exact ks|eapply transitive;[exact cut1|field room]]).
 assert (nw:derives G (Le (worker_bound K)(worker_bound N))) by (eapply transitive;[exact kw|eapply transitive;[exact cut1|field room]]).
 pose (cl:=and_left _ _ _ rows).
 assert (bt:derives G (Le t v)) by (eapply transitive;[exact (ArithmeticTypedSourceParallelEntries.field G (Hsrc H)(Succ n)t 1 ltac:(field rows))|field fields]).
 assert (bc:derives G (Le C v)) by (eapply transitive;[exact (ArithmeticTypedSourceParallelEntries.field G (Hsrc H)(Succ n)C 1 ltac:(field cl))|field fields]).
 unfold ArithmeticFusedHigherReturnReady.ready. apply and_intro;[exact mk|apply and_intro;[field room|apply and_intro]].
 - eapply ArithmeticFusedContractedPriceDestination.at_root;[field room|exact young|exact dest|exact rc|apply and_intro;field room|exact price|exact selected].
 - apply and_intro;[exact nk|apply and_intro;[exact nw|apply and_intro;[exact kw|apply and_intro]]].
   + eapply ArithmeticFusedHigherReturnCost.guards;first [exact room|exact bt|exact bc|field fields].
   + eapply (ArithmeticTypedDestinationCarriers.worker G (ArithmeticTypedSingleSetup.worker_source H) N ArithmeticHereditaryProgram.Push);
     [field seed|field room|eapply transitive;[exact to_s|eapply transitive;[field dest|eapply transitive;[exact cut0|field room]]]|
     eapply transitive;[exact to_w|eapply transitive;[field dest|eapply transitive;[exact cut0|field room]]]|field seed].
Defined.
Definition collect (output:derives G (ArithmeticFusedOuterRootOutput.output s n D E t C c)):
 derives G (ArithmeticFusedHigherReturnValue.result N (estimated v) one n D A t C U c).
Proof. eapply ArithmeticFusedHigherReturnReady.collect;[exact prepared|exact output]. Defined.
End Root.
End ArithmeticFusedHigherReturnAtRoot.
Print Assumptions ArithmeticFusedHigherReturnAtRoot.collect.
