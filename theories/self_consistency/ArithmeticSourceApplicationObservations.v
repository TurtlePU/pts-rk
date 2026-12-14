(** The exact data available after both application histories are opened.
    Typing at the tested head comes from the lambda body's generation rule,
    or from the dependent product's codomain premise for a neutral head. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticSourcePremiseInduction ArithmeticSourceLocations ArithmeticSourceApplicationSelection ArithmeticSourceNeutralEndpoint ArithmeticSelectedCodomainLeaves
 ArithmeticSourceTypedEndpoint ArithmeticSourceApplicationDeclarationOrigin ArithmeticOuterCodomainVariable ArithmeticSelectedSourceHistories ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticParallelPassBounds ArithmeticTypedSourceApplicationCases ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceLocalSweeps ArithmeticTypedSourceLocalWindows
 ArithmeticSourceModelWitnesses ArithmeticTypedSourceTransfer ArithmeticTermTowerBounds ArithmeticTypedSourceReadbackWindow ArithmeticTypedModelSyntax
 ArithmeticWorkerTransportNeutral ArithmeticTypedLambdaBody ArithmeticTypedSourceImages.
Module ArithmeticSourceApplicationObservations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation basis:=ArithmeticSourceApplicationSelection.basis.
Local Abbreviation target:=ArithmeticSourceApplicationSelection.target.
Local Abbreviation ann:=ArithmeticTypedSourceParallelEntries.annotation.
Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation data:=ArithmeticTypedSourceApplicationCases.data.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Opaque iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Record observations G b e mid stop r d h C (p w:fs) s mode v q L K u z:=Obs {
 source:basis G b e mid stop r d h C p s;
 children:derives G (data (at_model mid) p mode w);
 digit:derives G (digitF (e 6)(e 5)(final mid (w 15)) v);
 frame:derives G (ready v q);
 subject:derives G (seen v q (p 0)(ann mode w)(sub mode w)(w 2)(w 15) u L);
 codomain:derives G (seen v q (p 0)(ann mode w)(w 11)(w 2)(w 15) z K)}.
Definition lift G b e mid stop r d h C p w s mode v q L K u z J f (m:mv G J f) (O:observations G b e mid stop r d h C p w s mode v q L K u z):
 observations J b (act f e)(moved f mid)(moved f stop)(rn f r)(rn f d)(rn f h)(rn f C)(act f p)(act f w)(rn f s) mode (rn f v)(act f q)(rn f L)(rn f K)(rn f u)(rn f z).
Proof.
 destruct O as [B D V F H Z];constructor.
 - exact (ArithmeticSourceApplicationSelection.lift _ _ _ _ _ _ _ _ _ _ _ _ _ m B).
 - pose proof (m _ D) as z0;rewrite ArithmeticTypedSourceApplicationCases.data_rename,at_model_rename in z0;exact z0.
 - pose proof (m _ V) as z0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedSourceLocalWindows.final_ren in z0;exact z0.
 - pose proof (m _ F) as z0;rewrite ArithmeticParallelPassBounds.ready_rename in z0;exact z0.
 - pose proof (m _ H) as z0;rewrite ArithmeticSelectedSourceHistories.seen_ren,ArithmeticSourceApplicationSelection.ann_ren,ArithmeticSourceApplicationSelection.sub_ren in z0;exact z0.
 - pose proof (m _ Z) as z0;rewrite ArithmeticSelectedSourceHistories.seen_ren,ArithmeticSourceApplicationSelection.ann_ren in z0;exact z0.
Defined.
Lemma target_ren mode Z p w u z f:rename_formula f (target mode Z p w u z)=target mode (rename_parameters f Z)(act f p)(act f w)(rn f u)(rn f z).
Proof. destruct mode;[apply ArithmeticOuterCodomainVariable.sorted_ren|apply ArithmeticSourceTypedEndpoint.typed_ren]. Qed.
Definition resources P Q v:=And (conditions P)(And (conditions Q)(And (inc P Q)(And (Le (normal_bound P) v)
 (And (Le (iterate 384 v)(syntax_bound Q)) (Le (iterate 384 v)(normal_bound Q)))))).
Definition paid G b e mid stop r d h C p w s mode v q L K u z (O:observations G b e mid stop r d h C p w s mode v q L K u z):
 derives G (resources (at_model mid)(at_model stop) v).
Proof.
 destruct O as [B D V F H Z];pose proof (ArithmeticSourceApplicationSelection.window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D) as win.
 destruct B as [ce seg fund en rest rule raw gr origin].
 pose proof (ArithmeticSourceApplicationSelection.input _ _ _ fund) as mp;pose proof (conditions_at _ _ _ (and_left _ _ _ en)) as mq.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg fund en win V) as cc.
 assert (room:derives G (Le (iterate 384 v)(seed stop))) by (eapply transitive;[apply (height_monotone 384 1100);lia|do 2 eapply and_right;exact cc]).
 pose proof (transitive _ _ _ _ room (ArithmeticTypedModelSyntax.syntax_cover _ _)) as bs;pose proof (transitive _ _ _ _ room (ArithmeticTypedModelSyntax.normal_cover _ _)) as bn.
 unfold resources;apply and_intro;[exact mp|apply and_intro;[exact mq|apply and_intro;[|apply and_intro;[get cc|apply and_intro;assumption]]]].
 apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mp)|apply and_intro;[exact (ArithmeticTypedSourceTransfer.joint _ _ mq)|apply and_intro]].
 - eapply transitive;[eapply and_left;exact cc|eapply transitive;[apply increasing|exact bs]].
 - eapply transitive;[eapply and_left;eapply and_right;exact cc|eapply transitive;[apply increasing|exact bn]].
Defined.
Definition tested (mode:option ArithmeticWorkerTransportNeutral.kind) (w:fs):=match mode with None=>w 11|Some _=>sort(w 16) end.
Definition source_type G P p w mode (M:derives G (conditions P)) (D:derives G (data P p mode w)):
 derives G (typing P (Succ(p 0))(ext (p 1)(w 10))(sub mode w)(tested mode w)).
Proof.
 pose proof (and_left _ _ _ D) as child;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ child))) as df.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ child)))) as types.
 destruct mode as [k|];[get types|].
 pose proof (ArithmeticTypedSourceParallelEntries.selected G P p w None M D) as parts.
 eapply and_right;exact (ArithmeticTypedLambdaBody.body G (normal_bound P)(syntax_table P)(Succ(syntax_bound P))(normal_table P)(p 0)(p 1)(w 0)(w 1)(w 10)(w 11)
 (normal_model _ _ M) (and_left _ _ _ parts) (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ df)).
Defined.
End ArithmeticSourceApplicationObservations.
Print Assumptions ArithmeticSourceApplicationObservations.source_type.
