(** Apply the full-body induction to the ordinary zero-cutoff inputs of the
    existing substitution square, using independent observers on both images. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticParallelPassObservation ArithmeticNormalCallBounds ArithmeticScopeCarrier
 ArithmeticSuperdevelopmentSquareInputs ArithmeticSuperdevelopmentSquareEntry ArithmeticSuperdevelopmentSquareAt ArithmeticSuperdevelopmentSubstitutionSquare
 ArithmeticSuperdevelopmentSubstitutionActionModels ArithmeticSuperdevelopmentSubstitutionActionSyntax ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionArgumentAction
 ArithmeticSuperdevelopmentSubstitutionArgument ArithmeticSuperdevelopmentSubstitutionShiftModels ArithmeticSuperdevelopmentSubstitutionSupply ArithmeticSuperdevelopmentSubstitutionSupplyFrame
 ArithmeticSuperdevelopmentSubstitutionSupplyBudget ArithmeticFusedHigherSweepInduction ArithmeticFusedHigherSweepModels ArithmeticFusedHigherSweepSyntax ArithmeticSuperdevelopment
 ArithmeticFusedZeroFrameWitnesses ArithmeticWorkerBodyParallelProgram ArithmeticFusedZeroSelection ArithmeticFusedOuterComparison ArithmeticSourceModelWitnesses ArithmeticTypedModelSyntax ArithmeticAtomicContractumObserver.
Module ArithmeticFusedHigherSweepFunded.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation fr:=ArithmeticParallelPassObservation.frame. Local Abbreviation obs:=ArithmeticParallelPassObservation.obs. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation room:=ArithmeticSuperdevelopmentSquareEntry.room. Local Abbreviation width:=ArithmeticSuperdevelopmentSquareEntry.width. Local Abbreviation fields:=ArithmeticSuperdevelopmentSubstitutionSquare.fields.
Local Abbreviation scope:=ArithmeticScopeCarrier.scope_limit. Local Abbreviation both:=ArithmeticNormalCallBounds.both_head. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Local Abbreviation ps:=ArithmeticSuperdevelopmentSubstitutionActionModels.settings. Local Abbreviation raw:=ArithmeticSuperdevelopmentSubstitutionSupplyBudget.raw.
Local Abbreviation limit:=ArithmeticSuperdevelopmentSubstitutionSupply.limit. Local Abbreviation graph:=ArithmeticSuperdevelopment.model. Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation slots:=ArithmeticSuperdevelopmentSubstitutionSupplyFrame.slots.
Local Opaque ArithmeticTermTowerBounds.iterate.
Definition extend (p l r:nat->term) (N:parameters) i:=if i <? 30 then p i else if i <? 38 then l (i-30) else if i <? 46 then r (i-38) else
 match i-46 with 0=>syntax_bound N|1=>normal_bound N|2=>worker_bound N|3=>entry_bound N|4=>syntax_table N|5=>normal_table N|6=>worker_table N|_=>entry_table N end.
Definition extend_graph G p l r N (F:ps G p):ps G (extend p l r N).
Proof.
 destruct F as [arg0 eqn source checker target graph0 small s se e c b j i g ar aw];constructor;try assumption.
 destruct arg0 as [profile weakening one two three];constructor;try assumption.
 - destruct profile;constructor;assumption.
Defined.
Definition local G p l r N L n t x y a b z w (F:ps G p)(M:derives G (room p L))(Box:fields G L [b;a;y;x;t;t;n])
 (sc:derives G (ArithmeticSuperdevelopmentSquareAt.scoped (p 5)(Succ(p 4))n t x))(edge:derives G (pass (p 10)(p 11)n x y))
 (A:derives G (fact (p 9)(Succ(p 8)) Substitute [Zero;x;t;a]))(B:derives G (fact (p 9)(Succ(p 8)) Substitute [Zero;y;t;b]))
 (mn:derives G (conditions N))(nn:derives G (nf N n y))(ms:derives G (Le (scope(Succ(p 6)))(syntax_bound N)))(mc:derives G (Le (both (Succ(p 6))(Succ(p 6)))(normal_bound N)))
 (ml:derives G (fr l))(mr:derives G (fr r))(oa:derives G (obs l n a z))(ob:derives G (obs r n b w)):derives G (Eq z w).
Proof.
 pose (I:=ArithmeticSuperdevelopmentSquareInputs.data G p L n t t x y a b F M Box sc (or_left _ _ _ (eq_reflexivity _ _)) edge A B).
 pose (P:=extend p l r N).
 eapply (ArithmeticFusedHigherSweepInduction.agree G P (Succ n)t n Zero x y a b z w);[constructor|exact (and_right _ _ _ I)|exact nn|exact oa|exact ob].
 - exact (extend_graph G p l r N F).
 - exact ml.
 - exact mr.
 - exact mn.
 - exact ms.
 - exact mc.
Defined.
Definition extra N c:=sum [syntax_bound N;normal_bound N;scope(Succ c);both(Succ c)(Succ c)].
Lemma extra_ren N c f:rn f (extra N c)=extra (rename_parameters f N)(rn f c).
Proof. unfold extra;rewrite ArithmeticFusedOuterComparison.sum_ren;cbn [map];rewrite ArithmeticScopeCarrier.scope_limit_rename,ArithmeticNormalCallBounds.both_rename;reflexivity. Qed.
Definition observe G p l r N L n t x y a b z w (F:ps G p)(M:derives G (room p L))(Box:fields G L [b;a;y;x;t;t;n])
 (sc:derives G (ArithmeticSuperdevelopmentSquareAt.scoped (p 5)(Succ(p 4))n t x))(edge:derives G (pass (p 10)(p 11)n x y))
 (A:derives G (fact (p 9)(Succ(p 8)) Substitute [Zero;x;t;a]))(B:derives G (fact (p 9)(Succ(p 8)) Substitute [Zero;y;t;b]))
 (mn:derives G (conditions N))(nn:derives G (nf N n y))(ml:derives G (fr l))(mr:derives G (fr r))(oa:derives G (obs l n a z))(ob:derives G (obs r n b w)):derives G (Eq z w).
Proof.
 eapply (ArithmeticSourceModelWitnesses.with_model G (extra N (p 6)));intros K f R H T E step _ _ _ _ base.
 set (Q:=rename_parameters f N);rewrite extra_ren in base;fold Q in base;pose (c:=rn f(p 6));fold c in base;set (V:=ArithmeticTypedModelSyntax.instance (extra Q c) R H T E) in base.
 pose (psyn:=ArithmeticTypedModelSyntax.syntax_cover K (extra Q c));pose (pnormal:=ArithmeticTypedModelSyntax.normal_cover K (extra Q c)).
 assert (pay:forall d,ArithmeticFusedZeroSelection.position d [syntax_bound Q;normal_bound Q;scope(Succ c);both(Succ c)(Succ c)]->derives K (Le d (extra Q c))) by (intros d i;exact (ArithmeticFusedZeroSelection.component K _ d i)).
 Local Ltac pick:=repeat first [apply ArithmeticFusedZeroSelection.first|apply ArithmeticFusedZeroSelection.further].
 pose (q:=ren f p);pose (fq:=ArithmeticSuperdevelopmentSubstitutionActionModels.lift G p K f step q (fun _=>eq_refl) F).
 pose proof (step _ M) as mm;rewrite ArithmeticSuperdevelopmentSquareEntry.room_rename in mm.
 pose proof (step _ sc) as sc1;rewrite ArithmeticSuperdevelopmentSquareAt.scoped_rename in sc1.
 pose proof (step _ edge) as ed;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in ed.
 pose proof (step _ A) as a1;rewrite fact_rename in a1;pose proof (step _ B) as b1;rewrite fact_rename in b1.
 pose proof (step _ mn) as mn1;rewrite conditions_rename in mn1;pose proof (step _ nn) as nn1;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in nn1.
 pose proof (step _ ml) as ml1;rewrite ArithmeticParallelPassObservation.frame_rename in ml1;pose proof (step _ mr) as mr1;rewrite ArithmeticParallelPassObservation.frame_rename in mr1.
 pose proof (step _ oa) as s1;rewrite ArithmeticParallelPassObservation.obs_rename in s1;pose proof (step _ ob) as s2;rewrite ArithmeticParallelPassObservation.obs_rename in s2.
 cbn [rename_formula];eapply (local K q (ren f l)(ren f r)V (rn f L)(rn f n)(rn f t)(rn f x)(rn f y)(rn f a)(rn f b)(rn f z)(rn f w));
 [exact fq|exact mm| |exact sc1|exact ed|exact a1|exact b1|exact base| | | |exact ml1|exact mr1|exact s1|exact s2].
 - intros i ib;destruct i as [|[|[|[|[|[|[|i]]]]]]];try (cbn in ib;lia);
   first [exact (step _ (Box 0 ltac:(cbn;lia)))|exact (step _ (Box 1 ltac:(cbn;lia)))|exact (step _ (Box 2 ltac:(cbn;lia)))|exact (step _ (Box 3 ltac:(cbn;lia)))|exact (step _ (Box 4 ltac:(cbn;lia)))|exact (step _ (Box 5 ltac:(cbn;lia)))|exact (step _ (Box 6 ltac:(cbn;lia)))].
 - eapply (ArithmeticAtomicContractumObserver.transport K true Q V);[exact mn1|exact base|eapply transitive;[apply pay;pick|exact psyn]|eapply transitive;[apply pay;pick|exact pnormal]|exact nn1].
 - eapply transitive;[apply pay;pick|exact psyn].
 - eapply transitive;[apply pay;pick|exact pnormal].
Defined.
End ArithmeticFusedHigherSweepFunded.
Print Assumptions ArithmeticFusedHigherSweepFunded.observe.
