(** Select the observer digit, finite pass models and both histories in the
    source application window. The non-lambda case needs only codomain
    re-entry. The lambda case also needs typing of its subject endpoint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticTermTowerBounds
 ArithmeticClauseFormula ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticFusedZeroFrameWitnesses ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticTypedSourceBinderPackets ArithmeticTypedSourceGradeCertificate
 ArithmeticTypedSourceApplicationWindow ArithmeticTypedSourceApplicationReserve ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceApplicationCases
 ArithmeticSourceBinderLayout ArithmeticSourceLocations ArithmeticSourceStageConstruction ArithmeticSourceModelWitnesses ArithmeticSourceTreeInduction ArithmeticSourceBetaDirectWindow
 ArithmeticTypedSourceParallelEntries ArithmeticTypedSourceLocalWindows ArithmeticTypedSourceLocalSweeps ArithmeticParallelPassBounds ArithmeticSelectedSourceHistories
 ArithmeticSourceApplicationDeclarationOrigin ArithmeticSourceApplicationDirect ArithmeticSourceNeutralEndpoint ArithmeticSelectedCodomainLeaves ArithmeticSourceTypedEndpoint ArithmeticTypedModelSyntax ArithmeticWorkerTransportNeutral.
Module ArithmeticSourceApplicationSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax.ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticTypedSourceApplicationCases.act.
Local Abbreviation pi:=ArithmeticTypedSourceBinderPackets.pi.
Local Abbreviation sort:=ArithmeticTypedSourcePackets.sort.
Local Abbreviation win:=ArithmeticTypedSourceParallelFunding.window.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation digitF:=ArithmeticBoundedDigits.digitF.
Local Abbreviation final:=ArithmeticTypedSourceLocalSweeps.final.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ann:=ArithmeticTypedSourceParallelEntries.annotation.
Local Abbreviation sub:=ArithmeticTypedSourceParallelEntries.subject.
Local Abbreviation node:=ArithmeticTypedSourceApplicationCases.node.
Local Abbreviation data:=ArithmeticTypedSourceApplicationCases.data.
Local Abbreviation grade:=ArithmeticTypedSourceGradeCertificate.grade.
Local Abbreviation rule:=ArithmeticTypedSourceApplicationWindow.rule_code.
Local Abbreviation reserve:=ArithmeticTypedSourceApplicationReserve.reserve.
Local Abbreviation typed:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation result:=ArithmeticSourceApplicationDirect.result.
Local Ltac get h:=first [exact h|exact (and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in get a].
Local Ltac carry m H rule:=let x:=fresh in pose proof (m _ H) as x;rewrite rule in x;rewrite ?at_model_rename in x;exact x.
Record basis G b (e:fs) mid stop r d h C (p:fs) s:=Basis {
 cert:ArithmeticSourceTreeInduction.certificate G e;
 segment:derives G (supplied e);
 funded:derives G (ArithmeticSourceStageConstruction.funded e mid);
 last:derives G (ends e stop);
 room:derives G (Le (Add (index mid)(reserve r d))(index stop));
 code:derives G (Eq (rule b h C (p 2)(p 3)(p 4)(p 5)(p 6)(p 7)) r);
 row:derives G (fact (e 1)(Succ(e 0)) Substitute [Zero;p 4;p 7;s]);
 product:derives G (grade (at_model mid)(p 0)(p 1)(pi (p 6)(p 7)) d);
 declarations:ArithmeticSourceApplicationDeclarationOrigin.origin G e mid (p 0) C (p 1)}.
Definition lift G b e mid stop r d h C p s J f (m:mv G J f) (B:basis G b e mid stop r d h C p s):
 basis J b (act f e)(moved f mid)(moved f stop)(rn f r)(rn f d)(rn f h)(rn f C)(act f p)(rn f s).
Proof.
 destruct B as [ce seg fund en room0 code0 sub0 prod orig];constructor.
 - carry m ce model_rename. - carry m seg supplied_rename. - carry m fund ArithmeticSourceStageConstruction.funded_rename. - carry m en ends_rename.
 - exact (m _ room0).
 - pose proof (m _ code0) as z;cbn [rename_formula] in z;rewrite ArithmeticTypedSourceApplicationWindow.rule_code_rename in z;exact z.
 - carry m sub0 fact_rename.
 - pose proof (m _ prod) as z;unfold pi in z;rewrite ArithmeticTypedSourceGradeCertificate.grade_rename,at_model_rename,ArithmeticBinaryConstructors.binary_rename in z;exact z.
 - exact (ArithmeticSourceApplicationDeclarationOrigin.lift _ _ _ _ _ _ _ _ m orig).
Defined.
Definition input G e mid (F:derives G (ArithmeticSourceStageConstruction.funded e mid)):derives G (conditions (at_model mid)).
Proof. eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact F. Defined.
Definition window G b e mid stop r d h C p s w mode k (small:306+k<=4096) (B:basis G b e mid stop r d h C p s) (D:derives G (data (at_model mid) p mode w)):
 derives G (win e mid stop k (Succ(w 15))).
Proof. destruct B as [ce seg fund en room0 code0 sub0 prod orig];exact (ArithmeticTypedSourceParallelFunding.application_data _ k small b e mid stop r d h C p w (at_model mid) mode code0 seg fund en room0 (input _ _ _ fund) D prod). Defined.
Definition target (mode:option ArithmeticWorkerTransportNeutral.kind) Z (p w:fs) u z:=match mode with None=>typed Z (p 0)(p 1) u z (w 16)|Some _=>ArithmeticSelectedCodomainLeaves.sorted Z (p 0)(p 1) z (w 16) end.
Definition endpoints:=forall G b e mid stop r d h C (p w:fs) s mode v q L K u z,basis G b e mid stop r d h C p s->
 derives G (data (at_model mid) p mode w)->derives G (digitF (e 6)(e 5)(final mid (w 15)) v)->derives G (ready v q)->
 derives G (seen v q (p 0)(ann mode w)(sub mode w)(w 2)(w 15) u L)->derives G (seen v q (p 0)(ann mode w)(w 11)(w 2)(w 15) z K)->
 derives G (target mode (at_model stop) p w u z).
Definition observed G b e mid stop r d h C p w s mode v q L K u z (B:basis G b e mid stop r d h C p s)
 (D:derives G (data (at_model mid) p mode w)) (V:derives G (digitF (e 6)(e 5)(final mid (w 15)) v)) (F:derives G (ready v q))
 (H:derives G (seen v q (p 0)(ann mode w)(sub mode w)(w 2)(w 15) u L)) (Z:derives G (seen v q (p 0)(ann mode w)(w 11)(w 2)(w 15) z K))
 (T:derives G (target mode (at_model stop) p w u z)):derives G (result (at_model stop) p s d).
Proof.
 pose proof (window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D) as w1.
 pose proof (window _ _ _ _ _ _ _ _ _ _ _ _ _ 1434 ltac:(lia) B D) as w2.
 destruct B as [ce seg fund en room0 code0 sub0 prod orig].
 pose proof (input _ _ _ fund) as mp;pose proof (conditions_at _ _ _ (and_left _ _ _ en)) as mq.
 pose proof (ArithmeticSourceBetaDirectWindow.budget _ _ _ _ _ _ seg en w2 V) as paid.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ seg fund en w1 V) as cc.
 pose proof (transitive _ _ _ _ paid (ArithmeticTypedModelSyntax.syntax_cover _ _)) as bs;pose proof (transitive _ _ _ _ paid (ArithmeticTypedModelSyntax.normal_cover _ _)) as bn.
 eapply (ArithmeticSourceApplicationDirect.from_histories G e (at_model mid)(at_model stop) p w mode s d v q L K u z);
 [exact mp|exact mq|exact ce| |get cc|get cc|exact bs|exact bn|exact sub0|exact D|exact prod|exact F|exact H|exact Z|].
 - eapply transitive;[eapply and_left;eapply and_right;exact fund|];eapply transitive;[eapply and_right;eapply and_left;exact fund|].
   eapply transitive;[apply ArithmeticTypedModelSyntax.syntax_cover|eapply and_left;exact cc].
 - destruct mode as [k|];[|exact T].
   eapply (ArithmeticSourceNeutralEndpoint.application _ _ _ p w k z v q K);[exact mp|exact mq|get cc|get cc|exact bs|exact bn|exact D|eapply and_left;exact T|eapply and_right;exact T|exact F|exact Z].
Defined.
Lemma ann_ren mode w f:rn f (ann mode w)=ann mode (act f w).
Proof. destruct mode;reflexivity. Qed.
Lemma sub_ren mode w f:rn f (sub mode w)=sub mode (act f w).
Proof. destruct mode;reflexivity. Qed.
Definition at_digit G b e mid stop r d h C p w s mode v (B:basis G b e mid stop r d h C p s) (D:derives G (data (at_model mid) p mode w))
 (V:derives G (digitF (e 6)(e 5)(final mid (w 15)) v)) (E:endpoints):derives G (result (at_model stop) p s d).
Proof.
 pose proof (window _ _ _ _ _ _ _ _ _ _ _ _ _ 384 ltac:(lia) B D) as win0.
 destruct B as [ce seg fund en room0 code0 sub0 prod orig].
 pose proof (ArithmeticTypedSourceParallelEntries.selected _ _ p w mode (input _ _ _ fund) D) as parts.
 pose proof (ArithmeticTypedSourceLocalSweeps.at_row G e mid stop _ _ _ _ _ _ v seg fund win0 V parts) as full.
 eapply ArithmeticSelectedSourceHistories.observers;[exact full|];intros J f q u z L K m rd hu hz;rewrite ArithmeticSourceApplicationDirect.result_ren,at_model_rename.
 rewrite ann_ren,sub_ren in hu;rewrite ann_ren in hz.
 pose proof (lift _ _ _ _ _ _ _ _ _ _ _ _ _ m (Basis _ _ _ _ _ _ _ _ _ _ _ ce seg fund en room0 code0 sub0 prod orig)) as B'.
 pose proof (m _ D) as dd;rewrite ArithmeticTypedSourceApplicationCases.data_rename,at_model_rename in dd.
 pose proof (m _ V) as vv;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename,ArithmeticTypedSourceLocalWindows.final_ren in vv.
 eapply observed;[exact B'|exact dd|exact vv|exact rd|exact hu|exact hz|eapply E;[exact B'|exact dd|exact vv|exact rd|exact hu|exact hz]].
Defined.
Theorem select G b e mid stop r d h C p w s mode (B:basis G b e mid stop r d h C p s) (D:derives G (data (at_model mid) p mode w))
 (E:endpoints):derives G (result (at_model stop) p s d).
Proof.
 pose proof (window _ _ _ _ _ _ _ _ _ _ _ _ _ 1178 ltac:(lia) B D) as win0.
 pose proof (ArithmeticTypedSourceReadbackWindow.room _ _ _ _ _ win0) as wall.
 destruct B as [ce seg fund en room0 code0 sub0 prod orig].
 assert (bound:derives G (Le (final mid (w 15))(e 3))) by
 (eapply transitive;[apply (ArithmeticSourceBinderLayout.ordered 1100)|eapply transitive;[exact wall|do 2 eapply and_left;exact en]]).
 eapply (ArithmeticSourceModelWitnesses.with_digit G (e 3)(e 4)(e 5)(e 6)(final mid (w 15)) _ seg bound);intros J f v m _ v0.
 rewrite ArithmeticSourceApplicationDirect.result_ren,at_model_rename;rewrite ArithmeticTypedSourceLocalWindows.final_ren in v0.
 eapply at_digit;[exact (lift _ _ _ _ _ _ _ _ _ _ _ _ _ m (Basis _ _ _ _ _ _ _ _ _ _ _ ce seg fund en room0 code0 sub0 prod orig))|carry m D ArithmeticTypedSourceApplicationCases.data_rename|exact v0|exact E].
Qed.
End ArithmeticSourceApplicationSelection.
Print Assumptions ArithmeticSourceApplicationSelection.select.
