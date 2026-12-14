(** Obtain the selected checker and the authentic retained operand point
    on the captured path before starting the complete physical history. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedStampSupply
 ArithmeticTypedSourceTransfer ArithmeticTypingOffsetParameters ArithmeticArgumentPruning ArithmeticCapturedBetaEndpoint ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicOffsetEvidence
 ArithmeticFusedPathDeclarationAllocation ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedSelectedIndexedAtPoint
 ArithmeticFusedSelectedIndexedEndpoint ArithmeticProjectedRawInput ArithmeticProjectedNestedHistories ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedIndexedHistory.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation op:=ArithmeticTypingOffsetParameters.rename_parameters.
Local Abbreviation basis:=ArithmeticFusedPathDeclarationHead.basis. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation wide:=ArithmeticFusedPathDeclarationAllocation.wide.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:=(unary TSort). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation endpoint:=ArithmeticFusedSelectedIndexedEndpoint.use. Local Abbreviation bounds:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Definition consumer G q n y d result:=forall K f X,mv G K f->endpoint K X(rr f q)(rn f n)(rn f y)(rn f d)(rename_formula f result).
Local Ltac take m h law:=let e:=fresh in pose proof(m _ h)as e;rewrite law in e;exact e.
Theorem observed G Q F T A v r p q root s D C t U c d w control y result (base:basis G Q F T A(wide v)v r p q root s D C)
 (depth:derives G(Eq(r 0)(root 0)))(paid:derives G(bounds Q w))(classified:derives G(ty Q(Succ(s 0))(s 1)t U))
 (formation:derives G(ty(dst F T A)(Succ(s 0))(s 1)U(srt c)))(credit:derives G(Le(r 8)d))(clock:derives G(frm control))
 (scope:sc G(s 0)(s 3))(raw:val G w(s 0)(s 2)(s 3)U y)(use:consumer G control(s 0)y d result):derives G result.
Proof.
 pose(ready:=ArithmeticFusedPathDeclarationHead.ready base). pose(phys:=ArithmeticFusedPathDeclarationHead.physical base);pose(path:=and_left _ _ _ (and_right _ _ _ phys)).
 pose(site:=ArithmeticFusedSymbolicOffsetLambdaPath.travel G Q F T A(wide v)r p q root(r 1)s D ready(ArithmeticFusedPathDeclarationHead.frame base)(ArithmeticFusedPathDeclarationHead.start base)path).
 pose(wf:=ArithmeticFusedPathDeclarationSortRanks.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ base).
 pose(checker:=and_left _ _ _ (and_right _ _ _ ready)).
 eapply(ArithmeticFusedSymbolicOffsetEvidence.open0 G Q F r(s 0)(s 2)(s 1)D(s 3)result(imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ site))wf)).
 intros J f V m located;eapply(ArithmeticSelectedStampSupply.supply J(rename_parameters f(dst F T A)) _ ltac:(take m checker conditions_rename)).
 intros K g S P R W B more model M fr _ _;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(fg:=fun j=>g(f j));pose(join:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m more).
 pose(held:=ArithmeticFusedPathDeclarationHead.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ join base);rewrite ArithmeticFusedPathDeclarationAllocation.wide_ren in held.
 assert(eq:model=dst(op fg F)(rn fg T)(rn fg A))by(unfold model;rewrite ArithmeticCapturedBetaEndpoint.model_comp;reflexivity).
 rewrite eq in M,fr;pose(Y:=Settings(dst(op fg F)(rn fg T)(rn fg A))P R W B).
 pose proof(more _ located)as loc;rewrite ArithmeticFusedSymbolicOffsetEvidence.point_ren in loc;assert(renF:op g(op f F)=op fg F).
 { unfold op;rewrite ArithmeticTypingOffsetParameters.map_parameters_compose;apply ArithmeticTypingOffsetParameters.map_parameters_ext;intro x;exact(rename_term_comp x g f). }
 rewrite renF,ArithmeticCapturedBetaEndpoint.model_comp in loc;repeat rewrite rename_term_comp in loc.
 eapply(ArithmeticFusedSelectedIndexedAtPoint.history K(rename_parameters fg Q)(op fg F)(rn fg T)(rn fg A)(rn fg v)(rr fg r)(rr fg p)(rr fg q)(rr fg root)(rr fg s)(rn fg D)(rn fg C)(rn g V)(rn fg t)(rn fg U)(rn fg c)(rn fg d)(rn fg w)(rr fg control)(rn fg y)S P R W B(rename_formula fg result)held);
 first[exact(join _ depth)|exact M|exact fr|take join paid ArithmeticFusedPathDeclarationSquarePrice.bounds_ren|take join classified ArithmeticTypedEnvironmentSyntax.typing_rename|
   pose proof(join _ formation)as t0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in t0;exact t0|
   exact(join _ credit)|take join clock ArithmeticParallelPassObservation.frame_rename|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ join scope)|
   exact(ArithmeticProjectedNestedHistories.value_up _ _ _ _ _ _ _ K fg join raw)|exact(use K fg Y join)|idtac].
 unfold ArithmeticFusedSymbolicOffsetEvidence.point in loc|-*;unfold ArithmeticParallelPassObservation.ren in loc;cbn beta in loc;repeat rewrite rename_term_comp in loc;exact loc.
Qed.
Theorem original G Q F T A v r p q root s D C t U c d control y result (base:basis G Q F T A(wide v)v r p q root s D C)
 (depth:derives G(Eq(r 0)(root 0)))(classified:derives G(ty Q(Succ(s 0))(s 1)t U))(formation:derives G(ty Q(Succ(s 0))(s 1)U(srt c)))
 (credit:derives G(Le(r 8)d))(clock:derives G(frm control))(scope:sc G(s 0)(s 3))(raw:val G v(s 0)(s 2)(s 3)U y)(use:consumer G control(s 0)y d result):derives G result.
Proof.
 eapply(observed G Q F T A v r p q root s D C t U c d v control y result base depth(ArithmeticFusedPathDeclarationHead.small base)classified);
 [eapply ArithmeticTypedSourceTransfer.auxiliary;[exact(ArithmeticFusedPathDeclarationHead.inside base)|exact formation]|exact credit|exact clock|exact scope|exact raw|exact use].
Qed.
End ArithmeticFusedSelectedIndexedHistory.
Print Assumptions ArithmeticFusedSelectedIndexedHistory.original.
