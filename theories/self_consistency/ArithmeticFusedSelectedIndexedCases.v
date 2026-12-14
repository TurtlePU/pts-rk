(** Split the shape of the actual preceding operand. A lambda receives a
    calibrated mark before any copy. Every other operand keeps its signed
    original mark and its registered typed lookup. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticFusedPathDeclarationVariableLaw StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticDomainSyntax
 ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations
 ArithmeticWorkerBodyLabelledLambda ArithmeticTypingShiftSetup ArithmeticSourceBinderOffsets ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSelectedIndexedSigned ArithmeticFusedSelectedIndexedNeutralSigned
 ArithmeticFusedSelectedIndexedEndpoint ArithmeticDevelopedCapturedLive ArithmeticDevelopedSignedOrigin ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam). Local Abbreviation srt:=(unary TSort).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Abbreviation seed:=ArithmeticDevelopedCapturedLive.seed.
Local Abbreviation roots:=ArithmeticFusedPathDeclarationProductReceipt.receipt. Local Abbreviation rates:=ArithmeticFusedSelectedIndexedNeutralSigned.charges. Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use.
Local Abbreviation actual:=ArithmeticSourceBinderOffsets.input. Local Abbreviation ds:=ArithmeticTypingShiftSetup.rename_parameters.
Definition classify G u result
 (lambda:forall K f A t,mv G K f->derives K(Eq(rn f u)(lam A t))->derives K(rename_formula f result))
 (neutral:forall K f,mv G K f->derives K(Not(shape true(rn f u)))->derives K(rename_formula f result)):derives G result.
Proof.
 eapply or_elim;[apply(classical G(shape true u))| |].
 - eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 u);[|apply here]. unfold ArithmeticQuantifierBlocks.raise.
   eapply(lambda _ (fun i=>2+i)(Var 1)(Var 0));[intros C H;exact(ArithmeticSourceModelWitnesses.under_block 2(shape true u::G)u _ C(under _ _ _ H))|apply here].
 - pose(id:=fun i:nat=>i);rewrite <-(ArithmeticInductionSyntax.rename_identity result).
   eapply(neutral _ id);[intros C H;rewrite ArithmeticInductionSyntax.rename_identity;apply under;exact H|unfold id;rewrite ArithmeticClauseRenaming.term_identity;apply here].
Qed.
Definition products G X n k C D V b:=forall J f A B,mv G J f->derives J(Eq(rn f V)(pi A B))->derives J(roots(obs(ren f X))(rn f n)(rn f k)(rn f C)(rn f D)A B(rn f b)).
Definition prices G X n k C D T c u V i:=forall J f,mv G J f->derives J(Not(shape true(rn f u)))->
 rates J(ren f X)(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(rn f c)(rn f u)(rn f V)(rn f i).
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Theorem at_seed G X S n k C D T c u V b i d v q y result (H:seed G X S n k C D T c u V b i d v q)
 (O:derives G(actual(obs X)n D u V b i))(scope:sc G n u)(raw:val G v n k u T y)
 (product:products G X n k C D V b)(neutral:prices G X n k C D T c u V i)(go:endpoint G X q n y d result):derives G result.
Proof.
 destruct H as [M F N TY track un ut sorted cut credit nb ub tb clock].
 eapply(classify G u result).
 - intros K f A body m literal;pose(value:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ K f m raw).
   eapply(ArithmeticFusedSelectedIndexedSigned.at_value K(ren f X)(ds f S)(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(rn f c)(rn f u)(rn f V)(rn f b)(rn f i)(rn f d)(rn f v)(rr f q)(rn f y)A body(rn f b)_
   ltac:(take m M ArithmeticSelectedStampLeaves.ready_ren)ltac:(take m F ArithmeticSelectedDeclarationHead.inputs_ren)ltac:(take m N ArithmeticHereditaryNormalSyntax.normal_rename)
   ltac:(pose proof(m _ TY)as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in h;exact h)
   ltac:(take m track ArithmeticSelectedDeclarations.tracks_ren)ltac:(take m O ArithmeticSourceBinderOffsets.input_ren)literal(m _ cut)(m _ credit)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)value
   ltac:(take m clock ArithmeticParallelPassObservation.frame_rename));[|exact(ArithmeticFusedSelectedIndexedEndpoint.later _ _ _ _ _ _ _ _ _ m go)].
   intros J g B more eq;pose(join:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more);rewrite ren_comp;repeat rewrite rename_term_comp.
   rewrite rename_term_comp in eq;exact(product J(fun i=>g(f i))(rn g A)B join eq).
 - intros K f m rigid;pose(value:=ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ K f m raw).
   pose(Y:=ren f X);pose(nf0:=ltac:(take m N ArithmeticHereditaryNormalSyntax.normal_rename):derives K(ArithmeticHereditaryNormalSyntax.normal(obs Y)(Succ(rn f n))(rn f T))).
   pose proof(m _ TY)as body;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in body.
   eapply(ArithmeticDevelopedSignedOrigin.at_value K Y(ds f S)(rn f n)(rn f k)(rn f C)(rn f D)(rn f T)(rn f c)(rn f u)(rn f V)(rn f b)(rn f i)(rn f d)(rn f v)(rr f q)(rn f y)_
   ltac:(take m M ArithmeticSelectedStampLeaves.ready_ren)ltac:(take m F ArithmeticSelectedDeclarationHead.inputs_ren)nf0 body ltac:(take m track ArithmeticSelectedDeclarations.tracks_ren)
   ltac:(take m un ArithmeticHereditaryNormalSyntax.normal_rename)ltac:(take m ut ArithmeticTypedEnvironmentSyntax.typing_rename)ltac:(take m sorted ArithmeticWorkerBodyLabelledLambda.sorted_rename)
   (m _ cut)(m _ credit)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m scope)value ltac:(take m clock ArithmeticParallelPassObservation.frame_rename)).
   eapply ArithmeticFusedSelectedIndexedNeutralSigned.at_sources;[take m M ArithmeticSelectedStampLeaves.ready_ren|exact body|exact nf0|take m ut ArithmeticTypedEnvironmentSyntax.typing_rename|
    exact rigid|exact(neutral K f m rigid)|take m clock ArithmeticParallelPassObservation.frame_rename|exact(ArithmeticFusedSelectedIndexedEndpoint.later _ _ _ _ _ _ _ _ _ m go)].
Qed.
End ArithmeticFusedSelectedIndexedCases.
Print Assumptions ArithmeticFusedSelectedIndexedCases.at_seed.
