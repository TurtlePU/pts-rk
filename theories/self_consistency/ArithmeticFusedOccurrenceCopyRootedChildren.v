(** Retained constructors pass the source and output paths to the
    same child. Every child is packed with its own literal substitution,
    the previous operand, and the same registered root. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticOffsetShiftEnvelopes ArithmeticOffsetSubstitutionSetup
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticUniformSweepActions ArithmeticUniformSweepBeta ArithmeticUniformSweepBetaSource
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction ArithmeticFusedOccurrenceCopyInduction ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveBinder
 ArithmeticFusedOccurrenceCopyBinderParts ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyPosition ArithmeticFusedOccurrenceCopyAddress ArithmeticFusedOccurrenceCopyRooted
 ArithmeticFusedOccurrenceCopyPositionTrack ArithmeticFusedOccurrenceCopyRootedSite ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyRootedChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation models:=ArithmeticUniformStampObservers.models. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation select:=ArithmeticFusedOccurrenceCopyRootedSite.select.
Local Abbreviation op:=ArithmeticFusedOccurrenceCopyOperand.motive. Local Abbreviation extras:=ArithmeticFusedOccurrenceCopyOperand.extras. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action.
Local Abbreviation live:=ArithmeticFusedOccurrenceCopyPositionTrack.tracked. Local Abbreviation root:=ArithmeticFusedOccurrenceCopyRooted.active. Local Abbreviation env:=ArithmeticFusedOccurrenceCopyRootedSite.env.
Local Abbreviation size:=ArithmeticFusedOccurrenceCopyPosition.size. Local Abbreviation model:=ArithmeticFusedOccurrenceCopyPosition.model. Local Abbreviation label:=ArithmeticFusedOccurrenceCopyPosition.label.
Local Abbreviation fst0:=ArithmeticFusedOccurrenceCopyAddress.first. Local Abbreviation snd0:=ArithmeticFusedOccurrenceCopyAddress.second. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation app:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation btag:=ArithmeticSelectedStampViews.btag.
Local Abbreviation tag:=ArithmeticBinaryConstructors.tag. Local Abbreviation mode:=ArithmeticBinaryConstructors.mode. Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Definition rooms G p (r:fs):=forall i,i<4->derives G(Le(r i)(rank p)).
Definition pos Z p(r:fs):=live Z(rank p)(r 0)(r 1)(r 2)(r 3).
Definition at_child Q p cb u Z(r:fs):=root Q op(env p cb u Z(r 0)(r 1)(r 2)(r 3)).
Definition fields(r:fs)a k f x fl xl j i y z yl zl J I (h:nat):=
 nth h[r 0;r 1;r 2;r 3;a;k;f;x;fl;xl;j;i;y;z;yl;zl;J;I]Zero.
Definition paths G p Z (r:fs) a k m f x fl xl j i y z yl zl J I (M:derives G(model(size(rank p))Z))(B:rooms G p r)
 (H:derives G(pos Z p r a k(binary(tag m)f x)(label m j i fl xl)(binary(tag m)y z)(label m J I yl zl))):
 derives G(And(pos Z p r(fst0 a)k f fl y yl)(pos Z p r(snd0 a f)(next m k)x xl z zl)).
Proof.
 pose(v:=fields r a k f x fl xl j i y z yl zl J I);assert(br:forall i,i<4->derives G(Le(v i)(rank p)))by(intros t ht;do 4(destruct t as [|t];[apply B;lia|]);lia).
 apply and_intro;[exact(ArithmeticFusedOccurrenceCopyPositionTrack.descend G Z(rank p)m false v M br H)|exact(ArithmeticFusedOccurrenceCopyPositionTrack.descend G Z(rank p)m true v M br H)].
Defined.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem application G Q p cb u Z r a d n k arg mark price f x j fl xl gf hf gx hx y z v bl cl
 (T:derives G(model(size(rank p))Z))(B:rooms G p r)
 (pos0:derives G(pos Z p r a k(binary TApp f x)(app j fl xl)(binary TApp y z)(app v bl cl)))
 (M:derives G(models p))(C:derives G(cm cb))(old:derives G(good Q p(Succ n)(binary TApp f x)(app j fl xl)))
 (L:derives G(row p d(Succ n)f fl gf hf))(U:derives G(row p d(Succ n)x xl gx hx))
 (on:derives G(action(settings 6 p cb u)k n arg mark price Zero))
 (H:derives G(select p(Succ n)k(binary TApp f x)(app j fl xl)price))
 (S:derives G(moves cb k arg mark(binary TApp f x)(app j fl xl)(binary TApp y z)(app v bl cl))):
 derives G(And(at_child Q p cb u Z r n y bl)(at_child Q p cb u Z r n z cl)).
Proof.
 pose(pos1:=paths G p Z r a k AppNode f x fl xl j Zero y z bl cl v Zero T B pos0).
 pose(children:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p false false(Succ n)f x fl xl j Zero old).
 pose(selected:=ArithmeticSelectedStampViews.application G(guard p)(p 9)(limit(p 1))(p 6)(Succ n)k f x fl xl j price ltac:(get M)H).
 pose(parts:=ArithmeticOccurrenceCopyDescent.application G cb k arg mark f x fl xl j y z bl cl v C S).
 apply and_intro;[eapply(ArithmeticFusedOccurrenceCopyRootedSite.insert G Q p cb u Z(r 0)(r 1)(r 2)(r 3)n y bl f fl d gf hf arg mark price k(fst0 a))
 |eapply(ArithmeticFusedOccurrenceCopyRootedSite.insert G Q p cb u Z(r 0)(r 1)(r 2)(r 3)n z cl x xl d gx hx arg mark price k(snd0 a f))];first[apply B;lia|get pos1|exact L|exact U|get children|exact on|get selected|get parts].
Qed.
Definition binder_parts G Q p cb u Z r a d n k arg mark price f x j i fl xl gf hf gx hx y z v I bl cl (bit:bool) raised
 (T:derives G(model(size(rank p))Z))(B:rooms G p r)(m:=if bit then LamNode else PiNode)
 (pos0:derives G(pos Z p r a k(binary(btag bit)f x)(bind j i fl xl)(binary(btag bit)y z)(bind v I bl cl)))
 (M:derives G(models p))(old:derives G(good Q p(Succ n)(binary(btag bit)f x)(bind j i fl xl)))
 (L:derives G(row p d(Succ n)f fl gf hf))(U:derives G(row p d(Succ(Succ n))x xl gx hx))
 (on:derives G(action(settings 6 p cb u)k n arg mark price Zero))(body:derives G(action(settings 6 p cb u)(Succ k)(Succ n)raised mark price Zero))
 (H:derives G(select p(Succ n)k(binary(btag bit)f x)(bind j i fl xl)price))
 (images:derives G(ArithmeticOccurrenceBinderAction.images cb k arg mark f x fl xl y z bl cl raised)):
 derives G(And(at_child Q p cb u Z r n y bl)(at_child Q p cb u Z r(Succ n)z cl)).
Proof.
 pose(pos1:=paths G p Z r a k m f x fl xl j i y z bl cl v I T B ltac:(destruct bit;exact pos0)).
 pose(children:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true bit(Succ n)f x fl xl j i ltac:(destruct bit;exact old)).
 pose(selected:=ArithmeticSelectedStampViews.binder G(guard p)(p 9)(limit(p 1))(p 6)(Succ n)k f x fl xl j i price bit ltac:(get M)H).
 apply and_intro;[eapply(ArithmeticFusedOccurrenceCopyRootedSite.insert G Q p cb u Z(r 0)(r 1)(r 2)(r 3)n y bl f fl d gf hf arg mark price k(fst0 a))
 |eapply(ArithmeticFusedOccurrenceCopyRootedSite.insert G Q p cb u Z(r 0)(r 1)(r 2)(r 3)(Succ n)z cl x xl d gx hx raised mark price(Succ k)(snd0 a f))];first[apply B;lia|destruct bit;get pos1|exact L|exact U|destruct bit;get children|exact on|exact body|get selected|get images].
Defined.
End ArithmeticFusedOccurrenceCopyRootedChildren.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedChildren.application.
Print Assumptions ArithmeticFusedOccurrenceCopyRootedChildren.binder_parts.
