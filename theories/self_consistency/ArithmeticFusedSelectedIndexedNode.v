(** Align the physical rank's constructor with the original signed row.
    A source variable exposing an arbitrary compound result inherits the
    shifted argument tree. The other cases retain the original constructor. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticRankedRedexCases
 ArithmeticRankStampShiftFrame ArithmeticRankedSubstitutionNodeData ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedLambdaComparison ArithmeticUniformRankedNodes
 ArithmeticFusedOccurrenceCopyActiveOrigin ArithmeticFusedOccurrenceCopyMatch ArithmeticFusedOccurrenceCopyShiftChildren ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticOccurrenceCopyDescent
 ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedActivation ArithmeticFusedSelectedIndexedBasis
 ArithmeticFusedSelectedIndexedLayer ArithmeticFusedSelectedIndexedOperand ArithmeticOffsetSubstitutionSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedNode.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness
 ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation kind:=ArithmeticFusedOccurrenceCopyShiftChildren.node. Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation old:=ArithmeticFusedOccurrenceCopyMatch.old_rule. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation input:=ArithmeticFusedSelectedIndexedActivation.contents. Local Abbreviation state:=ArithmeticFusedSelectedIndexedBasis.basis. Local Abbreviation goal:=ArithmeticFusedSelectedIndexedLayer.goal.
Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box. Local Abbreviation current:=ArithmeticFusedOccurrenceCopyShiftReconstruction.current.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem node G X Z P w p A B h0 rootT b v s N E a c x t l T g h
 (H:state G X Z P w p A B h0 rootT)(top:derives G(current p b v s))(kids:data G(shape b v)(pars p)s)
 (stored:derives G(input X Z P w N E a c(s 1)x t l(source(shape b v)s)(stamp(shape b v)s)T g h)):derives G(goal A(cap X w)p b v s).
Proof.
 pose(orig:=ArithmeticFusedSelectedIndexedBasis.originals _ _ _ _ _ _ _ _ _ _ H).
 pose(pos:=and_right _ _ _ (and_left _ _ _ stored)).
 eapply(ArithmeticFusedOccurrenceCopyActiveOrigin.at_node G(src X)(box w)Zero N t l g h c x(w 6)(kind b v)(s 2)(s 3)(stamp(shape b v)s));
 [eapply and_left;eapply and_right;exact orig|get stored|exact(ArithmeticFusedSelectedIndexedBasis.copy _ _ _ _ _ _ _ _ _ _ H)|destruct b,v;get pos| |].
 - intros K f m hit;rewrite ArithmeticFusedSelectedIndexedLayer.goal_ren,ArithmeticFusedSelectedQueryTable.cap_ren.
   pose(hf:=ArithmeticFusedSelectedIndexedBasis.lift _ _ _ _ _ _ _ _ _ _ K f m H);destruct hf as [my signed mp paid cm paths book limit aux offset prev tree base ask].
   pose proof(m _ stored)as st;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in st.
   pose proof(m _ top)as rt;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.current_ren in rt.
   eapply ArithmeticFusedSelectedIndexedLayer.inherited;[get mp| |exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data G p b v s K f m kids)].
   eapply (ArithmeticFusedSelectedIndexedOperand.selected K(ren f X)(rp f P)(rr f w)(rr f p)(rn f N)(rn f E)(rn f a)(rn f c)(rn f(s 1))(rn f x)(rn f t)(rn f l)
    (source(shape b v)(rr f s))(stamp(shape b v)(rr f s))(rn f T)(rn f(s 0))(grade(shape b v)(rr f s))(flag(shape b v))Zero(rn f(w 7))(rn f h0));
   [exact paid|exact mp|exact cm|eapply and_right;eapply and_left;exact st|exact hit|get st|exact prev|exact tree|exact rt].
 - intros K f ov o m;cbn zeta;intros ed en et el eg eh inputs;rewrite ArithmeticFusedSelectedIndexedLayer.goal_ren,ArithmeticFusedSelectedQueryTable.cap_ren.
   pose(hf:=ArithmeticFusedSelectedIndexedBasis.lift _ _ _ _ _ _ _ _ _ _ K f m H).
   pose proof(m _ stored)as st;rewrite ArithmeticFusedSelectedIndexedActivation.contents_ren,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in st.
   rewrite ArithmeticFusedOccurrenceCopyMatch.match_kind in et,el,eg,eh,inputs.
   pose(align:=ArithmeticFusedSelectedIndexedActivation.source _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (symmetry _ _ _ en)(symmetry _ _ _ et)(symmetry _ _ _ el)(symmetry _ _ _ eg)(symmetry _ _ _ eh)st).
   eapply (ArithmeticFusedSelectedIndexedLayer.matched K(ren f X)(rn f Z)(rp f P)(rr f w)(rr f p)(rn f A)(rn f B)(rn f h0)(rn f rootT)b v ov(rr f s)o(rn f E)(rn f a)(rn f c)(rn f x)(rn f T));
   [exact hf|exact align|exact ed|destruct b,v,ov;exact inputs|exact(ArithmeticFusedOccurrenceCopyShiftReconstruction.lift_data G p b v s K f m kids)].
Qed.
End ArithmeticFusedSelectedIndexedNode.
Print Assumptions ArithmeticFusedSelectedIndexedNode.node.
