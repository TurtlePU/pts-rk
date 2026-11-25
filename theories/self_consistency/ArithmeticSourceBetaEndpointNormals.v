(** For the literal beta rule, recover both selected endpoints in the
    designated destination at domain grade zero, or at any domain grade
    when the normalized argument has a rigid head. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticSourceBetaSelection ArithmeticSelectedSourceHistories ArithmeticSourceBetaDirectWindow
 ArithmeticTypedSourceLocalSweeps ArithmeticBoundedDigits ArithmeticTypedSourceParallelFunding ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticSourceLocations
 ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceImages ArithmeticTypedModelSyntax ArithmeticGradedSourceCases
 ArithmeticWorkerBodyAtomicSyntax ArithmeticRankedEndpointObservation ArithmeticParallelPassBounds ArithmeticTypedSourceParallelContractum.
Module ArithmeticSourceBetaEndpointNormals.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation basis:=ArithmeticSourceBetaSelection.basis.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation cap0:=ArithmeticWorkerBodyAtomicSyntax.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation share:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Opaque iterate.
Theorem both G (e:fs) a b c r d i k w (p wa wc wt wx:fs) v q j h u z
 (X:basis G e a b c r d i k w p wa wc wt wx) (V:derives G (digitF (e 6)(e 5)(final w (p 12)) v)) (F:derives G (ready v q))
 (H:derives G (seen v q (p 2)(wa 7)(wt 7)(wx 7)(p 12) u j)) (K:derives G (seen v q (p 2)(wa 7)(wc 7)(wx 7)(p 12) z h))
 (choice:derives G (Or (Eq (p 12) Zero) (cap0 false (at_model w) (p 2)(wx 7)))):
 derives G (And (ArithmeticHereditaryNormalSyntax.normal (at_model b) (p 2) u) (ArithmeticHereditaryNormalSyntax.normal (at_model b) (p 2) z)).
Proof.
 destruct X as [tr o dom raw da dc dt dx].
 pose proof (ArithmeticSourceBinderTrip.segment tr) as sg;pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid;pose proof (ArithmeticSourceBinderTrip.last tr) as last.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr o dom) as win.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ sg paid last win V) as costs.
 assert (mp:derives G (conditions (at_model w))) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 assert (mz:derives G (conditions (at_model b))) by (eapply and_left;do 2 eapply and_right;eapply and_left;exact last).
 pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceImages.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ dx)) as nx.
 assert (bn:derives G (Le (p 2) v)) by (eapply transitive;[eapply (ArithmeticTypedSourceParallelEntries.field _ _ _ _ 0);exact nx|eapply and_left;eapply and_right;exact costs]).
 assert (sb:derives G (Le (iterate 386 v) (seed b))) by (eapply transitive;[apply (height_monotone 386 1100);lia|do 2 eapply and_right;exact costs]).
 pose proof (transitive _ _ _ _ sb (ArithmeticTypedModelSyntax.syntax_cover G (seed b))) as sx.
 pose proof (transitive _ _ _ _ sb (ArithmeticTypedModelSyntax.normal_cover G (seed b))) as ns.
 pose proof (and_right _ _ _ H) as ht;pose proof (and_right _ _ _ K) as hc.
 pose proof (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ F) as frame.
 eapply or_elim;[exact choice| |].
 - pose proof (ArithmeticGradedSourceCases.beta_window _ true _ _ _ _ _ _ _ p wa wc wt wx _ _ _ tr dom frame da dc dt dx ht) as a0.
   pose proof (ArithmeticGradedSourceCases.beta_window _ false _ _ _ _ _ _ _ p wa wc wt wx _ _ _ tr dom frame da dc dt dx hc) as b0.
   apply and_intro;eapply ArithmeticRankedEndpointObservation.zero;[apply under;exact mz|apply under;exact bn|apply under;exact sx|apply under;exact ns|apply here|apply under;exact a0|
   apply under;exact mz|apply under;exact bn|apply under;exact sx|apply under;exact ns|apply here|apply under;exact b0].
 - pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceImages.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ dt)) as nt.
   pose proof (ArithmeticTypedSourceImages.normal_value _ _ _ _ _ _ _ _ _ (ArithmeticTypedSourceImages.subject _ _ _ _ _ _ _ _ _ _ _ _ _ _ dc)) as nc.
   apply and_intro;[eapply (ArithmeticRankedEndpointObservation.atomic _ (at_model w) (at_model b) v q (p 2) (wt 7) (wx 7) j (p 12) u)|
    eapply (ArithmeticRankedEndpointObservation.atomic _ (at_model w) (at_model b) v q (p 2) (wc 7) (wx 7) h (p 12) z)].
   all:first [apply here|apply under;first [exact mp|exact mz|exact bn|exact sx|exact ns|exact F|exact nt|exact nc|exact ht|exact hc]].
Qed.
End ArithmeticSourceBetaEndpointNormals.
Print Assumptions ArithmeticSourceBetaEndpointNormals.both.
