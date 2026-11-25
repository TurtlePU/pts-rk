(** At rank one the literal generated call can be discharged in the original
    destination from the five proper child typings and the selected
    contraction. Final-subject normality is derived from those inputs. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticSourceModelWitnesses ArithmeticSourceLocations ArithmeticNeutralScopeInputs ArithmeticNeutralDependentSquare ArithmeticNeutralRawResult ArithmeticNeutralCompletedSquare ArithmeticNeutralLiteralProduct
 ArithmeticNeutralReadbackChildren ArithmeticNeutralTraceReadback ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticNeutralCommonSubstitutions ArithmeticNeutralApplicationTyping ArithmeticNeutralClassifierReadback
 ArithmeticSourceBetaCommonRoom ArithmeticSourceBetaLeafCases ArithmeticSourceBetaApplicationParts ArithmeticNormalizedApplicationOrigin ArithmeticSelectedSourceHistories ArithmeticTypedSourceImages
 ArithmeticProjectedSourceReserve ArithmeticTypedSourceTransfer ArithmeticTypedSourceParallelContractum ArithmeticParallelPassObservation ArithmeticParallelPassBounds ArithmeticProductResidualHistories
 ArithmeticFusedCompactVariableOrigin ArithmeticSourceTypedEndpoint ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallCongruence
 ArithmeticTermTowerBounds ArithmeticProjectedRawInput ArithmeticNormalizedProgram ArithmeticAuxiliaryTypingConstructors ArithmeticSourceSubstitutionReadbackPrice ArithmeticFormulaActions.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedLowerEntry ArithmeticCapturedIntermediate ArithmeticCapturedBetaEndpoint ArithmeticScopedApplicationCases ArithmeticApplicationResidualCases ArithmeticGreedyLocalPrice ArithmeticGreedyBoundedEndpoint ArithmeticSourceStageSelection ArithmeticNormalizedProgram ArithmeticParallelPassViewSyntax ArithmeticNeutralLiteralEndpoint.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedPhysicalRank ArithmeticCapturedLiteralEntry ArithmeticTypedProductGrades.
From PTSrk.SelfConsistency Require Import ArithmeticCapturedRankedLiteral ArithmeticCapturedDependentApplication ArithmeticGuardedCapturedArgument ArithmeticDiscreteOrder.
From PTSrk.SelfConsistency Require Import ArithmeticGradedSourceRemainder ArithmeticGreedyReturningApplication ArithmeticFusedZeroHead ArithmeticRankOneTerminal ArithmeticAtomicContractumObserver ArithmeticWorkerBodyAtomicSyntax ArithmeticDomainSyntax ArithmeticCapturedApplicationOrigin ArithmeticCapturedSourceApplication ArithmeticSourcePremiseInduction ArithmeticRankOneApplicationCases.
From PTSrk.SelfConsistency Require Import ArithmeticGuardedSourceArgument ArithmeticInductionSyntax ArithmeticClauseRenaming.
Module ArithmeticCapturedRankOneDigit.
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

Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation move:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation slots:=ArithmeticCapturedLiteralEntry.slots.
(** At rank one every suffix following the captured contraction is empty.
    Normal children and an atomic argument therefore suffice to observe the
    actual result, without assuming that result to be normal. *)
Theorem observe G P p q s n r u F V k z f a X
 (M:derives G (conditions P))(Frame:derives G (frm p))
 (NF:derives G (nf P n F))
 (Cap:derives G (cap p q s n r u F V k z f a))
 (One:derives G (Le r (Succ Zero)))
 (atomic:forall J g ann body,move G J g->derives J (Eq (rn g F)(lam ann body))->
   derives J (ArithmeticWorkerBodyAtomicSyntax.seen false (rename_parameters g P)(rn g n)(rn g V)))
 (use:forall J g Q,move G J g->derives J (conditions Q)->
   derives J (nf Q (rn g n)(rn g u))->derives J (rename_formula g X)):derives G X.
Proof.
 assert (K0:derives G (Eq k Zero)).
 { eapply forward;[apply arithmetic,order_zero|].
   apply ArithmeticDiscreteOrder.reflects;eapply transitive;[get Cap|exact One]. }
 assert (EF:derives G (Eq f F)) by (eapply ArithmeticGradedSourceRemainder.ends;[exact K0|get Cap]).
 assert (EA:derives G (Eq a V)) by (eapply ArithmeticGradedSourceRemainder.ends;[exact K0|get Cap]).
 assert (EZ:derives G (Eq z u)) by (eapply ArithmeticGradedSourceRemainder.ends;[exact K0|get Cap]).
 eapply (ArithmeticGreedyReturningApplication.open_beta G p f a z);[get Cap|].
 intros J g ann body m eq sub.
 assert (shape:derives J (Eq (rn g F)(lam ann body))) by (eapply transitivity;[apply symmetry;exact (m _ EF)|exact eq]).
 pose proof (m _ M) as mj;rewrite conditions_rename in mj.
 pose proof (m _ Frame) as fr;rewrite ArithmeticParallelPassObservation.frame_rename in fr.
 pose proof (m _ NF) as fn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in fn.
 assert (ln:derives J (nf (rename_parameters g P)(rn g n)(lam ann body))) by
   (eapply ArithmeticFactTransport.transport;[|exact fn];repeat first [split|apply eq_reflexivity|exact shape|exact tt]).
 pose proof (ArithmeticFusedZeroHead.second J (rename_parameters g P) ArithmeticBinaryConstructors.LamNode (rn g n) ann body mj ln) as bn.
 pose proof (atomic J g ann body m shape) as va.
 assert (aa:derives J (ArithmeticWorkerBodyAtomicSyntax.seen false (rename_parameters g P)(rn g n)(rn g a))) by
   (eapply ArithmeticFactTransport.transport;[|exact va];split;[apply eq_reflexivity|split;[apply symmetry;exact (m _ EA)|exact tt]]).
 eapply (ArithmeticAtomicContractumObserver.fresh J (rename_parameters g P) (rn g(p 2))(rn g(p 1)) body (rn g n) Zero (rn g a)(rn g z));
 [exact mj|eapply and_left;exact fr|exact sub|exact bn|exact aa|apply zero|].
 intros K h Q mh mq nz;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use K (fun i=>h(g i)) Q (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mh) mq).
 rewrite <-(rename_term_comp n h g),<-(rename_term_comp u h g).
 eapply ArithmeticFactTransport.transport;[|exact nz];split;[apply eq_reflexivity|split;[exact (mh _ (m _ EZ))|exact tt]].
Qed.

Theorem normal_at_digit G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I A B ca av cb bv s dc du aa bb k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (One:derives G (Le (p 12)(Succ Zero))):derives G (nf Q (p 2) u).
Proof.
 pose proof (ArithmeticCapturedIntermediate.model _ _ _ _ _ Place) as MQ.
 pose proof (ArithmeticTypedSourceTransfer.numeric G (at_model w) Q Natural [ca;av]
   (ArithmeticCapturedIntermediate.from_children _ _ _ _ _ Place) ltac:(get origin)) as num.
 assert (NF:derives G (nf Q (p 2) F)) by (near C).
 assert (Frame:derives G (frm (shr v q))).
 { apply ArithmeticTypedSourceParallelContractum.shared_model;destruct O as [src guard last frame0 term_t type_t];exact frame0. }
 eapply (observe G Q (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0);[exact MQ|exact Frame|exact NF|exact Cap|exact One| |].
 - intros J g ann body m shape.
   pose proof (ArithmeticCapturedPhysicalRank.future _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q f arg q0 F I A B ca av cb bv s dc du O E P0 HF Place origin NF J g ann body m shape) as ranks.
   pose proof (m _ MQ) as mj;rewrite conditions_rename in mj.
   pose proof (m _ C) as children;unfold ArithmeticNeutralLiteralEndpoint.smaller in children;cbn [rename_formula] in children;
     rewrite !ArithmeticFusedCompactVariableOrigin.typed_ren,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename in children.
   pose proof (m _ num) as nj;rewrite fact_rename in nj.
   eapply (ArithmeticRankOneTerminal.atomic J (rename_parameters g Q)(rn g(p 2))(rn g(p 3))(rn g aa)(rn g ca)(rn g av)(rn g bv)(rn g(p 12))(rn g V));
     [exact mj|near children|near children|near children|exact nj|exact ranks|exact (m _ One)].
 - intros J g N m mn nu;rewrite ArithmeticHereditaryNormalSyntax.normal_rename.
   pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ m Place) as place.
   destruct place as [mq fromC toC sx nx bs bn wi st].
   pose proof (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as source.
   pose proof (m _ (ArithmeticSourceBetaCommonRoom.depth _ _ _ _ _ _ source)) as depth.
   pose proof (m _ (and_left _ _ _ (ArithmeticSourceBetaCommonRoom.bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O))) as size;
     cbn [rename_formula] in size;rewrite ArithmeticTermTowerBounds.iterate_rename in size.
   eapply ArithmeticCapturedIntermediate.normal;[exact mn|exact mq|exact sx|exact nx| |exact size|exact nu].
   eapply transitive;[exact depth|apply ArithmeticTermTowerBounds.increasing].
Qed.

Theorem at_digit G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))

 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))(Nu:derives G (nf Q (p 2) u))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (One:derives G (Le (p 12)(Succ Zero)))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedRankedLiteral.at_digit _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 _ O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C Nu S T U Cap).
 intros J g body m eq ranked rows;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 assert (av0:derives J (Le (rn g av) Zero)).
 { apply ArithmeticDiscreteOrder.reflects;eapply transitive;[eapply and_left;exact ranked|exact (m _ One)]. }
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as oj.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ m Place) as rj;rewrite !at_model_rename in rj.
 eapply ArithmeticCapturedDependentApplication.open_rows;[exact rows|];intros K0 l x dx y dy ml rw;rewrite ArithmeticSourceTypedEndpoint.typed_ren.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ml oj) as ok0.
 pose proof (ArithmeticCapturedIntermediate.raise_room _ _ _ _ _ _ _ ml rj) as rk;rewrite !at_model_rename in rk.
 pose (slots0:=act l (act g (slots (p 2)(p 3) V aa bb u z ca av cb bv))).
 assert (guard:derives K0 (Imp (lambda(slots0 2))(Le (slots0 8) Zero))) by (apply imp_intro,under;exact (ml _ av0)).
 pose proof (ArithmeticGuardedCapturedArgument.returned _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ slots0 _ _ _ _ _ ok0 rk guard rw) as done.
 rewrite !at_model_rename.
 pose proof (ArithmeticCapturedIntermediate.to_original _ _ _ _ _ rk) as incl.
 eapply (ArithmeticCapturedDependentApplication.reenter K0 _ _ slots0 (rn l body) x dx y dy _ incl);[exact (ml _ (m _ grade))|exact rw|exact (and_left _ _ _ done)].
Qed.
Theorem from_children G Q e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (origin:derives G (parts (at_model w)(Succ(p 2))(xt (p 3)(wa 7)) f arg (wc 7) A B ca av cb bv s dc du))
 (Raw:derives G (model (wt0 w) R (Succ(wt0 w))))(Frm:derives G (frm q1))(Price:derives G (win q1 v ar br0 (p 12)))(Sc:sc G (Succ(p 2)) br0)
 (UP:derives G (Le prod (it 48 v)))(Branches:derives G (br (wt0 w) R q1 (p 2) Zero (wx 7) A B prod (p 12) lift ar br0 aa bb L H))
 (Place:ArithmeticCapturedIntermediate.room G (at_model w) Q (at_model b) v)
 (C:derives G (ArithmeticNeutralLiteralEndpoint.smaller Q (p 2)(p 3) F V aa bb z ca cb))
 (S:sc G (p 2) f0)(T:sc G (p 2) a0)(U:sc G (p 2) z0)
 (Cap:derives G (cap (shr v q)(shr v q0)(shr v q0)(p 2)(p 12) u F V k0 z0 f0 a0))
 (One:derives G (Le (p 12)(Succ Zero)))(grade:derives G (Eq cb (p 13))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (at_digit _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K A B ca av cb bv s dc du R q1 lift ar br0 aa bb L H prod k0 z0 f0 a0 O E P0 HF HA origin Raw Frm Price Sc UP Branches Place C);
   [|exact S|exact T|exact U|exact Cap|exact One|exact grade].
 exact (normal_at_digit _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I A B ca av cb bv s dc du aa bb k0 z0 f0 a0 O E P0 HF origin Place C Cap One).
Qed.
Local Ltac reduce_moves H:=unfold ArithmeticSourcePremiseInduction.acted,ArithmeticParallelPassObservation.ren in H;
 repeat first [rewrite ArithmeticCapturedApplicationOrigin.moved_comp in H|rewrite ArithmeticEquality.rename_term_comp in H].
Theorem returned (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K k0 z0 f0 a0
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (H0:ArithmeticCapturedApplicationOrigin.history G v q q0 (p 2)(p 12) u F V k0 z0 f0 a0)
 (One:derives G (Le (p 12)(Succ Zero))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticCapturedApplicationOrigin.original G e a b c r d i k w p wa wc wt wx v q j h u z f arg _ O E).
 intros J g R q1 xl ar br0 aa bb L H prod A B ca av cb bv t dc du m selected.
 destruct selected as [[[[[[[src grade] rw] fr] price] scope] up] branches].
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 eapply (ArithmeticCapturedIntermediate.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
 intros K0 l Q ml room;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gl:=fun i=>l(g i));pose (mg:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m ml).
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
 pose proof (children _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(ArithmeticParallelPassObservation.ren gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(ArithmeticParallelPassObservation.ren l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod) o2 eq2 p2 hf ha room src2 grade2 rw2 fr2 price2 sc2 bound2 tr2) as kids.
 pose proof (ArithmeticCapturedApplicationOrigin.history_up _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg H0) as hh;destruct hh as [sf sa sz contracted].
 rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 exact (from_children _ Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn gl f)(rn gl arg)(ArithmeticParallelPassObservation.ren gl q0)(rn gl F)(rn gl V)(rn gl I)(rn gl K)(rn l A)(rn l B)(rn l ca)(rn l av)(rn l cb)(rn l bv)(rn l t)(rn l dc)(rn l du)(rn l R)(ArithmeticParallelPassObservation.ren l q1)(rn l xl)(rn l ar)(rn l br0)(rn l aa)(rn l bb)(rn l L)(rn l H)(rn l prod)(rn gl k0)(rn gl z0)(rn gl f0)(rn gl a0)
   o2 eq2 p2 hf ha src2 rw2 fr2 price2 sc2 bound2 tr2 room kids sf sa sz contracted (mg _ One) grade2).
Qed.
Theorem application (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (One:derives G (Eq (p 12)(Succ Zero))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply (ArithmeticRankOneApplicationCases.literal _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K _ O E P0 HF HA One).
 - exact (ArithmeticCapturedDependentApplication.ordinary children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ f arg q0 F V I K O E P0 HF HA).
 - intros J g k0 z0 f0 a0 m sf sa sz initial;rewrite ArithmeticCapturedApplicationOrigin.reconvert in initial.
   assert (hist0:ArithmeticCapturedApplicationOrigin.history J (rn g v)(ArithmeticParallelPassObservation.ren g q)(ArithmeticParallelPassObservation.ren g q0)(rn g(p 2))(rn g(p 12))(rn g u)(rn g F)(rn g V) k0 z0 f0 a0) by (constructor;assumption).
   pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
   rewrite ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
   eapply (returned children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ArithmeticParallelPassObservation.ren g q0)(rn g F)(rn g V)(rn g I)(rn g K) k0 z0 f0 a0 o1).
   + pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
   + pose proof (m _ P0) as p0;rewrite ArithmeticParallelPassBounds.ready_rename in p0;exact p0.
   + pose proof (m _ HF) as hf;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf;exact hf.
   + pose proof (m _ HA) as ha;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha;exact ha.
   + exact hist0.
   + eapply left_equality;[apply symmetry;exact (m _ One)|apply reflexive].
Qed.
Theorem at_most_one (children:ArithmeticCapturedSourceApplication.child_cases) G e a b c r d i k w p wa wc wt wx v q j h u z f arg q0 F V I K
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f arg)))(P0:derives G (ready v q0))
 (HF:derives G (seen v q0 (p 2)(wa 7) f (wx 7)(p 12) F I))(HA:derives G (seen v q0 (p 2)(wa 7) arg (wx 7)(p 12) V K))
 (One:derives G (Le (p 12)(Succ Zero))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 eapply or_elim;[exact (forward _ _ _ (arithmetic _ _ (order_successor _ _)) One)| |].
 all:pose (g:=fun i:nat=>i).
 all:match goal with |-derives ?J _=>assert (m:move G J g) by (intros formula proof;unfold g;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact proof) end.
 all:pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o1.
 all:rewrite <-(ArithmeticInductionSyntax.rename_identity (endpt (at_model b)(p 2)(p 3) u z (p 13))),ArithmeticSourceTypedEndpoint.typed_ren,at_model_rename.
 - eapply (ArithmeticGuardedSourceArgument.beta _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ o1).
   apply imp_intro;unfold ArithmeticSourcePremiseInduction.acted,g;rewrite !ArithmeticClauseRenaming.term_identity;apply under,here.
 - eapply (application children _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (rn g f)(rn g arg)(ArithmeticParallelPassObservation.ren g q0)(rn g F)(rn g V)(rn g I)(rn g K) o1).
   + pose proof (m _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
   + pose proof (m _ P0) as p0;rewrite ArithmeticParallelPassBounds.ready_rename in p0;exact p0.
   + pose proof (m _ HF) as hf;rewrite ArithmeticSelectedSourceHistories.seen_ren in hf;exact hf.
   + pose proof (m _ HA) as ha;rewrite ArithmeticSelectedSourceHistories.seen_ren in ha;exact ha.
   + unfold ArithmeticSourcePremiseInduction.acted,g;rewrite !ArithmeticClauseRenaming.term_identity;apply here.
Qed.
End ArithmeticCapturedRankOneDigit.
Print Assumptions ArithmeticCapturedRankOneDigit.at_digit.
Print Assumptions ArithmeticCapturedRankOneDigit.observe.
Print Assumptions ArithmeticCapturedRankOneDigit.normal_at_digit.
Print Assumptions ArithmeticCapturedRankOneDigit.from_children.
Print Assumptions ArithmeticCapturedRankOneDigit.returned.
Print Assumptions ArithmeticCapturedRankOneDigit.application.
Print Assumptions ArithmeticCapturedRankOneDigit.at_most_one.
