(** Descend from the one certified copy, keeping its typed source path,
    its relative binder count, and its absolute selected index together. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticSelectedStampStorage ArithmeticSelectedStampViews ArithmeticRankedRedexProgram
 ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticFusedSelectedPath ArithmeticFusedSelectedPathRows ArithmeticFusedSelectedPathStart
 ArithmeticFusedSelectedIndexedQuery ArithmeticFusedSelectedIndexedPosition ArithmeticFusedSelectedIndexedLookup ArithmeticFusedSelectedTypedMarkRules ArithmeticFusedSelectedQueryCopy ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedContextDescent ArithmeticOccurrenceCopyDescent ArithmeticOffsetSubstitutionSetup ArithmeticRankedSubstitutionNodeData ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedIndexedPath.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation box:=ArithmeticFusedSelectedQuerySource.box.
Local Abbreviation width:=ArithmeticFusedSelectedQuerySource.width. Local Abbreviation cap:=ArithmeticFusedSelectedPath.capacity. Local Abbreviation room:=ArithmeticFusedSelectedPathRows.room.
Local Abbreviation model:=ArithmeticFusedSelectedPath.model. Local Abbreviation funded:=ArithmeticFusedSelectedPathStart.funded. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation pos:=ArithmeticFusedSelectedIndexedPosition.position. Local Abbreviation occ:=ArithmeticFusedSelectedIndexedQuery.occurrence.
Local Abbreviation sep:=ArithmeticFusedSelectedContextDescent.separated. Local Abbreviation app:=(binary TApp). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation stamp:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation tag:=ArithmeticSelectedStampViews.btag. Local Abbreviation xt:=(binary GExtend).
Definition resources X (w:fs):=And(model(cap(width X w))(w 14))(room(width X w)(w 1)Zero(w 12)(w 13)).
Lemma resources_ren X w f:rename_formula f(resources X w)=resources(ren f X)(rr f w).
Proof. unfold resources,room;cbn[rename_formula];rewrite ArithmeticFusedSelectedPath.model_ren,ArithmeticFusedSelectedPathStart.width_ren;reflexivity. Qed.
Definition pays G X P w N E b c n x t l u m T (O:derives G(pos X P w N E b c n x t l u m))(H:derives G(ty(obs X)N E t T)):
 derives G(room(width X w)E b t l).
Proof.
 pose(B:=ArithmeticFusedSelectedIndexedLookup.inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ O);pose(upper:=ArithmeticFusedSelectedQueryCopy.includes_source G X w).
 apply and_intro;[exact(transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 1 H)upper)|apply and_intro;[eapply and_left;exact B|apply and_intro]].
 - exact(transitive _ _ _ _ (ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 2 H)upper).
 - eapply and_left;do 4 eapply and_right;exact B.
Qed.
Definition initialize G X P w T y m (H:derives G(pos X P w(w 0)(w 1)Zero(w 4)(w 3)(w 5)(w 12)(w 13)y m))
 (T0:derives G(ty(obs X)(w 0)(w 1)(w 12)T))(M:derives G(model(cap(width X w))(w 14))):
 derives G(And(resources X w)(occ X P w(w 0)(w 1)Zero(w 4)(w 3)(w 5)(w 12)(w 13)y m)).
Proof. pose(R:=pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H T0);apply and_intro;[apply and_intro;assumption|apply and_intro;[eapply ArithmeticFusedSelectedPathRows.root;assumption|exact H]]. Qed.
Definition forget G X P w N E b c n x t l u m(H:derives G(pos X P w N E b c n x t l u m)):derives G(sep X P w N E b c n x t l u m).
Proof. apply and_intro;[eapply and_right;eapply and_left;exact H|eapply and_right;exact H]. Defined.
Definition keep G X P w N E b c n x t l u m(I:derives G(Eq c(Add(w 4)b)))(H:derives G(sep X P w N E b c n x t l u m)):
 derives G(pos X P w N E b c n x t l u m).
Proof. apply and_intro;[apply and_intro;[exact I|eapply and_left;exact H]|eapply and_right;exact H]. Defined.
Definition application G X P w N E b c n x f a j l r y z fl fr v T (M:derives G(ready X))(C:derives G(cm(box w)))(F:derives G(resources X w))
 (old:derives G(ty(obs X)N E(app f a)T))(O:derives G(occ X P w N E b c n x(app f a)(stamp j l r)(app y z)(stamp v fl fr))):
 derives G(And(occ X P w N E b c n x f l y fl)(occ X P w N E b c n x a r z fr)).
Proof.
 pose(H:=and_right _ _ _ O);pose(I:=and_left _ _ _ (and_left _ _ _ H));pose(R:=pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ H old).
 pose(cp:=ArithmeticOccurrenceCopyDescent.application G(box w)c x(w 6)f a l r j y z fl fr v C(and_right _ _ _ (and_right _ _ _ H))).
 pose(child:=ArithmeticSelectedStampViews.application G(ArithmeticSelectedStampStorage.size(obs X))(selections X)(ArithmeticHereditaryNormalSetup.syntax_bound(obs X))(ArithmeticHereditaryNormalSetup.syntax_table(obs X))N c f a l r j(w 7)
 (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ M))))(and_left _ _ _ (and_right _ _ _ H))).
 pose(down:=fun side=>ArithmeticFusedSelectedPathRows.descend G(width X w)(w 14)(w 1)(w 12)(w 13)E b f a l r j Zero false side false
 (and_left _ _ _ F)(and_right _ _ _ F)R(and_left _ _ _ O)tt).
 apply and_intro;apply and_intro;[exact(down false)| |exact(down true)|];apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;exact child|eapply and_left;eapply and_right;exact cp]|
 eapply and_left;exact H|apply and_intro;[eapply and_right;exact child|do 2 eapply and_right;exact cp]].
Qed.
Theorem binder G X P w N E b c n x A t z i T V U v o l r fl fr bit g dom parentT rootT result
 (M:derives G(ready X))(C:derives G(cm(box w)))(F:derives G(resources X w))(paid:derives G(funded X P w))
 (base:derives G(ty(obs X)(w 0)(w 1)(w 12)rootT))(typed:derives G(ty(obs X)N E(binary(tag bit)A t)parentT))
 (nf:derives G(ArithmeticHereditaryNormalSyntax.normal(obs X)N A))(sort:derives G(ArithmeticWorkerBodyLabelledLambda.sorted(obs X)N E A z i))
 (body:derives G(ty(obs X)(Succ N)(xt E A)t T))(H:derives G(occ X P w N E b c n x(binary(tag bit)A t)(bind g dom l r)(binary(tag bit)U V)(bind v o fl fr)))
 (go:forall K f y,mv G K f->derives K(occ(ren f X)(rp f P)(rr f w)(rn f N)(rn f E)(rn f b)(rn f c)(rn f n)(rn f x)(rn f A)(rn f l)(rn f U)(rn f fl))->
 derives K(occ(ren f X)(rp f P)(rr f w)(Succ(rn f N))(xt(rn f E)(rn f A))(Succ(rn f b))(Succ(rn f c))(Succ(rn f n))y(rn f t)(rn f r)(rn f V)(rn f fr))->derives K(rename_formula f result)):derives G result.
Proof.
 pose(pos0:=and_right _ _ _ H);pose(I:=and_left _ _ _ (and_left _ _ _ pos0));pose(R:=pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos0 typed).
 eapply(ArithmeticFusedSelectedContextDescent.binder_at G X P w N E b c n x A t z i T(w 12)rootT g dom l r bit U V v o fl fr result M
 (and_left _ _ _ paid)(and_left _ _ _ (and_right _ _ _ paid))base(and_right _ _ _ (and_right _ _ _ paid))C nf sort body(forget _ _ _ _ _ _ _ _ _ _ _ _ _ _ pos0)).
 intros K f y mv0 raised left right;pose(ww:=rr f w);pose(Y:=ren f X);pose(P0:=rp f P).
 pose(p1:=keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ (mv0 _ I)left).
 assert(next:derives K(Eq(Succ(rn f c))(Add(ww 4)(Succ(rn f b)))))by(eapply transitivity;[apply successor;exact(mv0 _ I)|apply symmetry;apply arithmetic,addition_successor]).
 pose(p2:=keep _ _ _ _ _ _ _ _ _ _ _ _ _ _ next right).
 pose proof(mv0 _ body)as bt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in bt.
 pose(child:=pays _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ p2 bt).
 pose proof(mv0 _ F)as ff;rewrite resources_ren in ff.
 pose proof(mv0 _ (and_left _ _ _ H))as from;rewrite ArithmeticFusedSelectedIndexedQuery.path_ren,ArithmeticBinaryConstructors.binary_rename in from.
 pose proof(mv0 _ R)as room0;unfold room in room0;cbn[rename_formula]in room0;rewrite ArithmeticBinaryConstructors.binary_rename in room0.
 unfold bind in from,room0;rewrite !ArithmeticCallSyntax.pair_rename in from,room0.
 eapply(go K f y mv0);apply and_intro;first[exact p1|exact p2|idtac].
 - exact(ArithmeticFusedSelectedPathRows.descend K(width Y ww)(ww 14)(ww 1)(ww 12)(ww 13)(rn f E)(rn f b)(rn f A)(rn f t)(rn f l)(rn f r)(rn f g)(rn f dom) true false bit (and_left _ _ _ ff)(and_right _ _ _ ff)room0 from tt).
 - exact(ArithmeticFusedSelectedPathRows.descend K(width Y ww)(ww 14)(ww 1)(ww 12)(ww 13)(rn f E)(rn f b)(rn f A)(rn f t)(rn f l)(rn f r)(rn f g)(rn f dom) true true bit (and_left _ _ _ ff)(and_right _ _ _ ff)room0 from child).
Qed.
End ArithmeticFusedSelectedIndexedPath.
Print Assumptions ArithmeticFusedSelectedIndexedPath.application.
