(** Discharge the unchanged head with the same child provider as the
    contracting head, and recover all endpoint fields left by the lower call. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticNeutralScopeInputs ArithmeticNeutralDependentSquare ArithmeticNeutralRawResult ArithmeticNeutralCompletedSquare ArithmeticNeutralLiteralProduct
 ArithmeticNeutralReadbackChildren ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticNeutralCommonSubstitutions ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback
 ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticNormalizedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticTypedSourceImages
 ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticProductResidualHistories
 ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticFormulaActions.
From PTSrk.SelfConsistency Require Import ArithmeticNeutralLiteralEndpoint ArithmeticNeutralSourceOrigin ArithmeticParallelPassModels ArithmeticSourcePremiseInduction ArithmeticTypedEnvironmentSyntax.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedApplicationOrigin ArithmeticCapturedIntermediate ArithmeticCapturedLiteralEntry ArithmeticCapturedLowerEntry ArithmeticCapturedBetaEndpoint ArithmeticScopedApplicationCases ArithmeticJointBetaInputs ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticNeutralSourceApplication.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedSourceApplication ArithmeticInductionSyntax ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseRenaming ArithmeticClauseFormula.
Module ArithmeticCapturedDependentApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation app:=(binary TApp).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation typed:=ArithmeticFusedCompactVariableOrigin.typed.
Local Abbreviation raw P op vals:=(fact (syntax_table P)(Succ(syntax_bound P)) op vals).
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation seen:=ArithmeticSelectedSourceHistories.seen.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation wt0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation tcost:=ArithmeticNeutralTraceReadback.budget.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac near H:=first [get H|let a:=constr:(and_left _ _ _ H) in get a|let a:=constr:(and_right _ _ _ H) in near a].
Local Ltac eqs:=repeat first [split|apply eq_reflexivity|exact tt|assumption].

Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation cap:=ArithmeticCapturedApplicationOrigin.history.
Local Abbreviation store:=ArithmeticCapturedIntermediate.room.
Local Ltac carry m H law:=let c:=fresh in pose proof (m _ H) as c;rewrite law in c;exact c.
Lemma smaller_ren Q n D F V aa bb z ca cb g:rename_formula g (kids Q n D F V aa bb z ca cb)=kids (rename_parameters g Q)(rn g n)(rn g D)(rn g F)(rn g V)(rn g aa)(rn g bb)(rn g z)(rn g ca)(rn g cb).
Proof. unfold kids;cbn [rename_formula];rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition typed_up G Q S n D t z (M:derives G (inc Q S))(C:derives G (typed Q n D t z)):derives G (typed S n D t z).
Proof. apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary G Q S ArithmeticNormalizedProgram.Typing _ M (and_left _ _ _ C))|exact (ArithmeticTypedSourceTransfer.auxiliary G Q S ArithmeticNormalizedProgram.Normal _ M (and_right _ _ _ C))]. Defined.
Definition smaller_up G Q S n D F V aa bb z ca cb (M:derives G (inc Q S))(C:derives G (kids Q n D F V aa bb z ca cb)):derives G (kids S n D F V aa bb z ca cb).
Proof. unfold kids;repeat first [solve [eapply typed_up;[exact M|get C]]|apply and_intro]. Qed.
Theorem neutral_children (step:ArithmeticCapturedSourceApplication.child_cases):ArithmeticNeutralSourceApplication.child_cases.
Proof.
 intros G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod O E P0 HF HA NL src grade rw fr price sc0 up branches.
 eapply (ArithmeticCapturedIntermediate.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O).
 intros J g Q m room;rewrite smaller_ren,at_model_rename;rewrite !at_model_rename in room.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 eapply (smaller_up J Q);[exact (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ room)|].
 eapply (step J Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K)(rn g A)(rn g B)(rn g ca)(rn g av)(rn g cb)(rn g bv)(rn g s)(rn g dc)(rn g du)(rn g R)(act g q1)(rn g lift)(rn g ar)(rn g br0)(rn g aa)(rn g bb)(rn g L)(rn g H)(rn g prod) o1).
 - pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
 - carry m P0 ArithmeticParallelPassBounds.ready_rename.
 - carry m HF ArithmeticSelectedSourceHistories.seen_ren.
 - carry m HA ArithmeticSelectedSourceHistories.seen_ren.
 - exact room.
 - pose proof (m _ src) as s0;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in s0;exact s0.
 - exact (m _ grade).
 - pose proof (m _ rw) as rw0;rewrite model_rename in rw0;cbn [rename_term] in rw0;rewrite ArithmeticNeutralProductHistory.raw_ren in rw0;exact rw0.
 - carry m fr ArithmeticParallelPassObservation.frame_rename.
 - carry m price ArithmeticNeutralProjectionBudget.window_ren.
 - exact (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m sc0).
 - pose proof (m _ up) as up0;cbn [rename_formula] in up0;rewrite ArithmeticTermTowerBounds.iterate_rename in up0;exact up0.
 - pose proof (m _ branches) as bs;rewrite ArithmeticProductResidualHistories.branches_ren,ArithmeticNeutralProductHistory.raw_ren in bs;exact bs.
Qed.
Definition open_rows G Q v s body X (F:derives G (rows Q v s body))
 (go:forall J g x h y j,ext G J g->derives J (row (rename_parameters g Q)(act g s)(rn g body) x h y j)->derives J (rename_formula g X)):derives G X.
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact F];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 4 G (it 3671 v) U);exact (go _ _ (Var 3)(Var 2)(Var 1)(Var 0) m (here K U)) end.
Qed.
Definition reenter G Q S s body x h y j g (M:derives G (inc Q S))(Eqg:derives G (Eq (s 9) g))
 (R:derives G (row Q s body x h y j))(lower:derives G (ty S (s 0)(s 1)(s 5)(s 6))):derives G (endpt S (s 0)(s 1)(s 5)(s 6) g).
Proof.
 assert (u:derives G (nf Q (s 0)(s 5))) by (get R).
 assert (z:derives G (typed Q (s 0)(s 1)(s 6)(srt(s 9)))) by (get R).
 pose proof (typed_up G Q S _ _ _ _ M z) as z1.
 assert (sg:derives G (Eq (srt(s 9))(srt g))) by (unfold srt,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact Eqg]).
 apply and_intro;[exact lower|apply and_intro;[exact (ArithmeticTypedSourceTransfer.auxiliary _ Q S ArithmeticNormalizedProgram.Normal _ M u)|apply and_intro;[|eapply and_right;exact z1]]].
 eapply ArithmeticFactTransport.transport;[|eapply and_left;exact z1];repeat first [split|apply eq_reflexivity|exact sg|exact tt].
Qed.
Definition ordinary (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K)):
 derives G (Imp (Not(lambda F))(endpt (at_model b)(p 2)(p 3) u z (p 13))).
Proof.
 apply imp_intro;pose (J:=Not(lambda F)::G);pose (g:=fun i:nat=>i).
 assert (m:ext G J g) by (intros formula proof;unfold g;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact proof).
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 rewrite <-(ArithmeticInductionSyntax.rename_identity (endpt (at_model b)(p 2)(p 3) u z (p 13))),ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 eapply (ArithmeticNeutralSourceApplication.neutral (neutral_children children) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K) o1).
 - pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
 - carry m P0 ArithmeticParallelPassBounds.ready_rename.
 - carry m HF ArithmeticSelectedSourceHistories.seen_ren.
 - carry m HA ArithmeticSelectedSourceHistories.seen_ren.
 - unfold g;rewrite ArithmeticClauseRenaming.term_identity;apply here.
Qed.
(** Preservation is consumed only at the two supplied raw substitutions and
    readbacks. The caller may recover typing in any checker included in Z. *)
Definition preservation G P Z v n D F V u z grade:=forall J f Q A B ca av cb bv body,
 ext G J f->store J (rename_parameters f P) Q (rename_parameters f Z)(rn f v)->
 derives J (Eq cb (rn f grade))->derives J (Eq (rn f F)(lam A body))->
 forall K g x h y j,ext J K g->
 derives K (row (rename_parameters g Q)(act g (slots (rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j)->
 derives K (ty (rename_parameters g (rename_parameters f Z))(rn g(rn f n))(rn g(rn f D))(rn g(rn f u))(rn g(rn f z))).
Definition finish G P Z v n D F V u z grade (lower:preservation G P Z v n D F V u z grade):
 ArithmeticCapturedSourceApplication.continuation G P Z v n D F V u z grade (endpt Z n D u z grade).
Proof.
 intros J f Q A B ca av cb bv body m place eqg fun0 rs;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 eapply open_rows;[exact rs|];intros K g x h y j mg rw;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof (mg _ (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ place)) as iq;rewrite ArithmeticTypedSourceTransfer.includes_rename in iq.
 eapply (reenter K (rename_parameters g Q)(rename_parameters g(rename_parameters f Z))(act g(slots(rn f n)(rn f D)(rn f V) A B (rn f u)(rn f z) ca av cb bv))(rn g body) x h y j (rn g(rn f grade)));[exact iq|exact (mg _ eqg)|exact rw|].
 exact (lower J f Q A B ca av cb bv body m place eqg fun0 K g x h y j mg rw).
Qed.
Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (Nu:derives G (nf (at_model b)(p 2) u))
 (lower:forall J g k0 z0 f0 a0,ext G J g->cap J (rn g v)(act g q)(act g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0->
 preservation J (at_model(moved g w))(at_model(moved g b))(rn g v)(rn g(p 2))(rn g(p 3))(rn g F)(rn g V)(rn g u)(rn g z)(rn g(p 13))):
 derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedSourceApplication.analyze children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K _ O E P0 HF HA Nu);
 [exact (ordinary children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K O E P0 HF HA)|].
 intros J g k0 z0 f0 a0 m c0;rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename;apply finish;exact (lower J g k0 z0 f0 a0 m c0).
Qed.
End ArithmeticCapturedDependentApplication.
Print Assumptions ArithmeticCapturedDependentApplication.application.
