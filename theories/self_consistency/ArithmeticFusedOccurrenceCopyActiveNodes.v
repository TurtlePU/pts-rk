(** A retained constructor supplies both descendant activations. Each
    child keeps the original occurrence, its own decoration and the
    substitution actually used at that depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticRankedOccurrenceInduction ArithmeticRankedRedexProgram ArithmeticSelectedStampProgram ArithmeticSelectedStampViews
 ArithmeticUniformStampObservers ArithmeticOffsetShiftEnvelopes ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderAction
 ArithmeticFusedOccurrenceCopyTreeLive ArithmeticFusedOccurrenceCopyActive ArithmeticFusedOccurrenceCopyActiveSite.
Module ArithmeticFusedOccurrenceCopyActiveNodes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation fs:=(nat->term). Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation rank:=ArithmeticUniformStampObservers.row.
Local Abbreviation guard:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Definition sel(p:fs)n k t l g:=ArithmeticSelectedStampProgram.selected(p 9)(guard p)n k t l g.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Local Abbreviation app:=(binary TApp). Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation active:=ArithmeticFusedOccurrenceCopyActive.active.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation btag:=ArithmeticSelectedStampViews.btag. Local Abbreviation images:=ArithmeticOccurrenceBinderAction.images.
Local Ltac get H:=first[exact H|exact (and_left _ _ _ H)|let t:=constr:(and_right _ _ _ H) in get t].
Theorem application G Q R w p cb aux d n k arg mark price f x j fl xl gf hf gx hx y z v bl cl
 (M:derives G(models p))(C:derives G(cm cb))
 (old:derives G(good Q p(Succ n)(app f x)(stamp j fl xl)))
 (L:derives G(rank p d(Succ n)f fl gf hf))(U:derives G(rank p d(Succ n)x xl gx hx))
 (act:derives G(test R(settings w p cb aux)k n arg mark price Zero))
 (H:derives G(sel p(Succ n)k(app f x)(stamp j fl xl)price))
 (S:derives G(moves cb k arg mark(app f x)(stamp j fl xl)(app y z)(stamp v bl cl))):
 derives G(And(active Q R(4+w)(settings w p cb aux)n y bl)(active Q R(4+w)(settings w p cb aux)n z cl)).
Proof.
 pose (children:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p false false(Succ n)f x fl xl j Zero old).
 pose (selected:=ArithmeticSelectedStampViews.application G(guard p)(p 9)(limit(p 1))(p 6)(Succ n)k f x fl xl j price ltac:(get M) H).
 pose (parts:=ArithmeticOccurrenceCopyDescent.application G cb k arg mark f x fl xl j y z bl cl v C S).
 apply and_intro;
 [eapply (ArithmeticFusedOccurrenceCopyActiveSite.insert G Q R w p cb aux n y bl f fl d gf hf arg mark price k)
 |eapply (ArithmeticFusedOccurrenceCopyActiveSite.insert G Q R w p cb aux n z cl x xl d gx hx arg mark price k)];
 first[exact L|exact U|get children|exact act|get selected|get parts].
Qed.
Theorem binder G Q R w p cb aux d n k arg mark price A t j i al tl ga ha gt ht bit y z bl cl raised
 (M:derives G(models p))(old:derives G(good Q p(Succ n)(binary(btag bit)A t)(bind j i al tl)))
 (L:derives G(rank p d(Succ n)A al ga ha))(U:derives G(rank p d(Succ(Succ n))t tl gt ht))
 (base:derives G(test R(settings w p cb aux)k n arg mark price Zero))
 (advance:derives G(ArithmeticOccurrenceBinderAction.raised cb arg raised)->derives G(test R(settings w p cb aux)(Succ k)(Succ n)raised mark price Zero))
 (H:derives G(sel p(Succ n)k(binary(btag bit)A t)(bind j i al tl)price))
 (S:derives G(images cb k arg mark A t al tl y z bl cl raised)):
 derives G(And(active Q R(4+w)(settings w p cb aux)n y bl)(active Q R(4+w)(settings w p cb aux)(Succ n)z cl)).
Proof.
 pose (children:=ArithmeticFusedOccurrenceCopyTreeLive.children G Q p true bit(Succ n)A t al tl j i ltac:(destruct bit;exact old)).
 pose (selected:=ArithmeticSelectedStampViews.binder G(guard p)(p 9)(limit(p 1))(p 6)(Succ n)k A t al tl j i price bit ltac:(get M) H).
 apply and_intro;
 [eapply (ArithmeticFusedOccurrenceCopyActiveSite.insert G Q R w p cb aux n y bl A al d ga ha arg mark price k)
 |eapply (ArithmeticFusedOccurrenceCopyActiveSite.insert G Q R w p cb aux(Succ n)z cl t tl d gt ht raised mark price(Succ k))];
 first[exact L|exact U|get children|exact base|apply advance;get S|get selected|get S].
Qed.
End ArithmeticFusedOccurrenceCopyActiveNodes.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveNodes.application.
Print Assumptions ArithmeticFusedOccurrenceCopyActiveNodes.binder.
