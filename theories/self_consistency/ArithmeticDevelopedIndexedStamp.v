(** A classifier at an arbitrary retained declaration is marked using the
    original lookup itself. The zero-offset prefix at its actual context
    records that declaration even when several binders precede it. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourceTransfer ArithmeticTypingContext ArithmeticTypedOffsetPrefix
 ArithmeticTypingOffsetParameters ArithmeticSelectedDeclarations ArithmeticSelectedDeclarationTransport ArithmeticSelectedDeclarationHead
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedStampTyping ArithmeticSelectedStampSynthesis ArithmeticSelectedStampInduction
 ArithmeticRankStampWitness ArithmeticRankStampChildren ArithmeticRankStampRequest ArithmeticWorkerBodyLabelledLambda ArithmeticArgumentPruning
 ArithmeticSelectedStampStorage ArithmeticSelectedStampSupply ArithmeticSourceModelWitnesses ArithmeticSelectedStampProgram ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticDevelopedIndexedStamp.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lk:=ArithmeticTypedEnvironmentSyntax.lookup. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation srt:=(unary TSort). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation tracks:=ArithmeticSelectedDeclarations.tracks.
Local Abbreviation pref:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation base:=ArithmeticSelectedDeclarationTransport.source.
Local Abbreviation frm S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)).
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Definition declaration G X n C k A a i (M:derives G(ready X))(K:derives G(lk(obs X)C k A))(V:derives G(sorted(obs X)n C A a i)):
 derives G(tracks(prefixes X)n C k i).
Proof.
 pose(P:=obs X). pose(F:=prefixes X). pose(env:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ M))).
 pose(cfg:=and_left _ _ _ env). pose(inc:=and_left _ _ _ (and_right _ _ _ env)).
 pose(wf:=ArithmeticTypingContext.typing_context _ _ _ _ _ _ _ _ _ (normal_model _ _ (and_left _ _ _ M))(and_left _ _ _ V)).
 pose(v:=fun j=>nth j[n;C;Zero;k;A;a]Zero).
 eapply(ArithmeticSelectedDeclarations.close G F n C k i v);[apply zero|].
 apply and_intro;[apply arithmetic,addition_zero|apply and_intro;[apply arithmetic,addition_zero|apply and_intro]].
 - eapply ArithmeticTypedOffsetPrefix.initial;[exact cfg|exact(ArithmeticTypedSourceTransfer.auxiliary G P(base F) ArithmeticNormalizedProgram.Wf _ inc wf)].
 - apply and_intro;[exact(ArithmeticTypedSourceTransfer.numeric G P(base F)Lookup _ inc K)|apply and_intro].
   + exact(ArithmeticTypedSourceTransfer.auxiliary G P(base F)ArithmeticNormalizedProgram.Typing _ inc (and_left _ _ _ V)).
   + exact(ArithmeticTypedSourceTransfer.numeric G P(base F)Natural _ inc(and_right _ _ _ V)).
Qed.
Definition at_tracked G X S n C T c k i Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)n T))(T0:derives G(ty(obs X)n C T(srt c)))(V:derives G(tracks(prefixes X)n C k i))
 (grade:derives G(Le i(ArithmeticRankStampWitness.width(obs X))))(cut:derives G(Le k n))
 (go:forall J f l h,mv G J f->derives J(payload(ren f X)(rn f n)(rn f C)(rn f T)Zero l h)->
 derives J(sel(obs(ren f X))(selections(ren f X))(rn f n)(rn f k)(rn f T)l(rn f i))->derives J(rename_formula f Z)):derives G Z.
Proof.
 assert(B:derives G(output X n C T Zero)).
 { eapply(ArithmeticSelectedStampTyping.top G X(Succ T)n C T c);[|apply reflexive|exact N|exact T0].
   unfold ArithmeticSelectedStampInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under.
   exact(ArithmeticDomainDeductions.fresh_all G _ (ArithmeticSelectedStampSynthesis.rows G X S M F)). }
 pose(width:=(fst(ArithmeticRankStampChildren.top_input G(obs X)n C T c N T0))0 ltac:(lia)).
 eapply open_output;[exact B|];intros J f m l h marked.
 eapply(go J f l h m marked). eapply choose;[eapply and_right;eapply and_right;exact marked| | |exact(m _ cut)|].
 - exact(m _ (transitive _ _ _ _ cut width)).
 - exact(m _ grade).
 - pose proof(m _ V)as r;rewrite ArithmeticSelectedDeclarations.tracks_ren in r;exact r.
Qed.
Definition at_lookup G X S n C T c k A a i Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)n T))(T0:derives G(ty(obs X)n C T(srt c)))(K:derives G(lk(obs X)C k A))
 (V:derives G(sorted(obs X)n C A a i))(cut:derives G(Le k n))
 (go:forall J f l h,mv G J f->derives J(payload(ren f X)(rn f n)(rn f C)(rn f T)Zero l h)->
 derives J(sel(obs(ren f X))(selections(ren f X))(rn f n)(rn f k)(rn f T)l(rn f i))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(at_tracked G X S n C T c k i Z M F N T0 (declaration G X n C k A a i M K V)
 (ArithmeticRankStampChildren.num_width G(obs X)a i 1(and_right _ _ _ V))cut go).
Qed.
End ArithmeticDevelopedIndexedStamp.
Print Assumptions ArithmeticDevelopedIndexedStamp.declaration.
Print Assumptions ArithmeticDevelopedIndexedStamp.at_lookup.
