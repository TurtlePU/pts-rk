(** Select the checker, hidden product and actual dependent substitution at
    a contraction of the original source application. *)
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
Module ArithmeticCapturedSourceApplication.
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
Definition child_cases:=forall G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod,
 (obs G e a b c r d i k w p wa wc wt wx v q j h u z)->(derives G (Eq (wt 7)(app f arg)))->(derives G (ready v q0))->
 (derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))->(derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))->(ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)->
 (derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))->(derives G (Eq cb (p 13)))->
 (derives G (model (wt0 w) R (Succ(wt0 w))))->(derives G (frm q1))->(derives G (win q1 v ar br0 (p 12)))->(sc G (Succ(p 2)) br0)->
 (derives G (Le prod (it 48 v)))->(derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))->
 derives G (ArithmeticNeutralLiteralEndpoint.smaller Q(p 2)(p 3) F V aa bb z ca cb).

Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation hist:=ArithmeticCapturedApplicationOrigin.history.
Local Abbreviation store:=ArithmeticCapturedIntermediate.room.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
Local Abbreviation rows:=ArithmeticCapturedLowerEntry.bounded_rows.
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac reduce_moves H:=unfold ArithmeticSourcePremiseInduction.acted,act in H;repeat first [rewrite ArithmeticCapturedApplicationOrigin.moved_comp in H|rewrite ArithmeticEquality.rename_term_comp in H].
Lemma rows_ext Q v s t b (E:forall i,s i=t i):rows Q v s b=rows Q v t b.
Proof. unfold rows,ArithmeticCapturedLowerEntry.row,ArithmeticParallelPassBounds.acted;repeat rewrite E;reflexivity. Qed.
Lemma slots_moved g n D a A B u z ca av cb bv i:act g (slots n D a A B u z ca av cb bv) i=slots (rn g n)(rn g D)(rn g a)(rn g A)(rn g B)(rn g u)(rn g z)(rn g ca)(rn g av)(rn g cb)(rn g bv) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]];cbn [act slots nth];try reflexivity;destruct i;reflexivity. Qed.
Definition continuation G P Z v n D F V u z grade X:=forall J g Q aa bb ca av cb bv body,
 ext G J g->store J (rename_parameters g P) Q (rename_parameters g Z)(rn g v)->
 derives J (Eq cb (rn g grade))->derives J (Eq (rn g F)(lam aa body))->
 derives J (rows Q (rn g v)(slots (rn g n)(rn g D)(rn g V) aa bb (rn g u)(rn g z) ca av cb bv) body)->derives J (rename_formula g X).
(** Keep the five computed premise typings beside the actual captured
    histories. Adjacent return rows need the selected operator's type. *)
Local Abbreviation kids:=ArithmeticNeutralLiteralEndpoint.smaller.
Lemma kids_ren Q n D F V aa bb z ca cb g:rename_formula g (kids Q n D F V aa bb z ca cb)=
 kids (rename_parameters g Q)(rn g n)(rn g D)(rn g F)(rn g V)(rn g aa)(rn g bb)(rn g z)(rn g ca)(rn g cb).
Proof. unfold kids;cbn [rename_formula];rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition detailed G P Z v n D F V u z grade X:=forall J g Q aa bb ca av cb bv body,
 ext G J g->store J (rename_parameters g P) Q (rename_parameters g Z)(rn g v)->
 derives J (Eq cb (rn g grade))->derives J (Eq (rn g F)(lam aa body))->
 derives J (kids Q (rn g n)(rn g D)(rn g F)(rn g V) aa bb (rn g z) ca cb)->
 derives J (rows Q (rn g v)(slots (rn g n)(rn g D)(rn g V) aa bb (rn g u)(rn g z) ca av cb bv) body)->derives J (rename_formula g X).
Theorem returned_with_children (children:child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0 X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (H0:hist G v q q0 (p 2)(p 12) u F V k0 z0 f0 a0)(Nu:derives G (nf (at_model b)(p 2) u))
 (ret:detailed G (at_model w)(at_model b) v (p 2)(p 3) F V u z (p 13) X):derives G X.
Proof.
 eapply (ArithmeticCapturedApplicationOrigin.original G e a b c r d i k w p wa wc wt wx v q j h u z f arg X O E).
 intros J g R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du m selected.
 destruct selected as [[[[[[[src grade] rw] fr] price] scope] up] branches].
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 eapply (ArithmeticCapturedIntermediate.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
 intros K0 l Q ml room;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gl:=fun i=>l(g i));pose (mg:=join _ _ _ _ _ m ml).
 rewrite !at_model_rename in room.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg O) as o2.
 rewrite !ArithmeticCapturedApplicationOrigin.moved_comp in room;rewrite ArithmeticEquality.rename_term_comp in room.
 pose proof (mg _ E) as eq2;cbn [rename_formula] in eq2;rewrite ArithmeticBinaryConstructors.binary_rename in eq2.
 pose proof (mg _ P0) as p2;rewrite ArithmeticParallelPassBounds.ready_rename in p2.
 pose proof (mg _ HF) as hf;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf;pose proof (mg _ HA) as ha;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha.
 pose proof (ml _ src) as src2;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src2;cbn [rename_term] in src2;reduce_moves src2.
 pose proof (ml _ grade) as grade2;cbn [rename_formula] in grade2;reduce_moves grade2.
 pose proof (ml _ rw) as rw2;rewrite model_rename in rw2;cbn [rename_term] in rw2;rewrite ArithmeticNeutralProductHistory.raw_ren in rw2;reduce_moves rw2.
 pose proof (ml _ fr) as fr2;rewrite ArithmeticParallelPassObservation.frame_rename in fr2.
 pose proof (ml _ price) as price2;rewrite ArithmeticNeutralProjectionBudget.window_ren in price2;reduce_moves price2.
 pose proof (ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ ml scope) as sc2;cbn [rename_term] in sc2;reduce_moves sc2.
 pose proof (ml _ up) as bound2;cbn [rename_formula] in bound2;rewrite ArithmeticTermTowerBounds.iterate_rename in bound2;reduce_moves bound2.
 pose proof (ml _ branches) as tr2;rewrite ArithmeticProductResidualHistories.branches_ren,ArithmeticNeutralProductHistory.raw_ren in tr2;reduce_moves tr2.
 pose proof (children _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(act gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(act l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod) o2 eq2 p2 hf ha room src2 grade2 rw2 fr2 price2 sc2 bound2 tr2) as kids.
 pose proof (ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg H0) as hh;destruct hh as [sf sa sz contracted].
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o2) as base;destruct base as [mp mz inc ps pn rs ns nn dd].
 pose proof (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o2) as sizes.
 pose proof (mg _ Nu) as nuc;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,at_model_rename in nuc.
 assert (ni:derives K0 (nf Q (rn gl(p 2))(rn gl u))).
 { eapply (ArithmeticCapturedIntermediate.normal K0 _ Q);[exact mz|exact (ArithmeticCapturedIntermediate.model _ _ _ _ _ room)|exact (ArithmeticCapturedIntermediate.syntax_paid _ _ _ _ _ room)|exact (ArithmeticCapturedIntermediate.normal_paid _ _ _ _ _ room)|eapply transitive;[exact nn|apply ArithmeticTermTowerBounds.increasing]|get sizes|exact nuc]. }
 eapply (ArithmeticCapturedLiteralEntry.at_digit _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(act gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(act l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod)(rn gl k0)(rn gl z0)(rn gl f0)(rn gl a0));[exact o2|exact eq2|exact p2|exact hf|exact ha|exact src2|exact rw2|exact fr2|exact price2|exact sc2|exact bound2|exact tr2|exact room|exact kids|exact ni|exact sf|exact sa|exact sz|exact contracted|].
 intros M t0 body mt shape lower;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (phi:=fun i=>t0(l(g i)));pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ mt room) as room3;rewrite !at_model_rename in room3;reduce_moves room3.
 pose proof (mt _ grade2) as gr3;cbn [rename_formula] in gr3;reduce_moves gr3.
 eapply (ret M phi (rename_parameters t0 Q)(rn t0(rn l aa))(rn t0(rn l bb))(rn t0(rn l ca))(rn t0(rn l av))(rn t0(rn l cb))(rn t0(rn l bv)) body (join _ _ _ _ _ mg mt)).
 - rewrite !at_model_rename;exact room3.
 - unfold phi;rewrite ArithmeticEquality.rename_term_comp;exact gr3.
 - unfold phi,gl in shape|-*;rewrite ArithmeticEquality.rename_term_comp in shape;exact shape.
 - pose proof (mt _ kids) as selected;rewrite kids_ren in selected;unfold phi,gl in selected|-*;reduce_moves selected;repeat rewrite ArithmeticEquality.rename_term_comp;exact selected.
 - eapply (eq_rect _ (derives M) lower). unfold phi,gl;repeat rewrite ArithmeticEquality.rename_term_comp.
   apply rows_ext;intro i0;rewrite slots_moved;unfold ArithmeticSourcePremiseInduction.acted;repeat rewrite ArithmeticEquality.rename_term_comp;reflexivity.
Qed.
Theorem returned (children:child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0 X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (H0:hist G v q q0 (p 2)(p 12) u F V k0 z0 f0 a0)(Nu:derives G (nf (at_model b)(p 2) u))
 (ret:continuation G (at_model w)(at_model b) v (p 2)(p 3) F V u z (p 13) X):derives G X.
Proof.
 eapply (returned_with_children children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K k0 z0 f0 a0 X O E P0 HF HA H0 Nu).
 intros J g Q aa bb ca av cb bv t m place grade shape _ rows0;exact (ret J g Q aa bb ca av cb bv t m place grade shape rows0).
Qed.
Theorem analyze (children:child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (Nu:derives G (nf (at_model b)(p 2) u))(plain:derives G (Imp (Not(lambda F)) X))
 (ret:forall J g k0 z0 f0 a0,ext G J g->
 hist J (rn g v)(act g q)(act g q0)(rn g (p 2))(rn g (p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0->
 continuation J (at_model(moved g w))(at_model(moved g b))(rn g v)(rn g(p 2))(rn g(p 3))(rn g F)(rn g V)(rn g u)(rn g z)(rn g(p 13))(rename_formula g X)):derives G X.
Proof.
 pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as base;destruct base as [mp mz inc sx nx rs rn0 depth ctx].
 eapply (ArithmeticScopedApplicationCases.literal G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K X O E P0 HF HA).
 - apply imp_intro;eapply imp_elim;[apply under;exact plain|]. eapply (ArithmeticJointBetaInputs.source_not_lambda _ (at_model b)(p 2) F V);[apply under;exact mz|].
   eapply ArithmeticFactTransport.transport;[|apply under;exact Nu];repeat first [split|apply eq_reflexivity|apply here|exact tt].
 - intros J g k0 z0 f0 a0 m sf sa sz initial;rewrite ArithmeticCapturedApplicationOrigin.reconvert in initial.
   assert (hist0:hist J (rn g v)(act g q)(act g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0) by (constructor;assumption).
   pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
   eapply (returned children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(act g q0)(rn g F)(rn g V)(rn g I)(rn g K) k0 z0 f0 a0 _ o1).
   + pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
   + carry m P0 ArithmeticParallelPassBounds.ready_rename.
   + carry m HF ArithmeticSelectedSourceHistories.seen_ren.
   + carry m HA ArithmeticSelectedSourceHistories.seen_ren.
   + exact hist0.
   + pose proof (m _ Nu) as nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,at_model_rename in nu;exact nu.
   + exact (ret J g k0 z0 f0 a0 m hist0).
Qed.
End ArithmeticCapturedSourceApplication.
Print Assumptions ArithmeticCapturedSourceApplication.analyze.
