(** Derive the substituted classifier's grade-zero row from the two
    actual typings and the declaration at the removed index. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticOrderDeductions ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations ArithmeticRankStampChildren ArithmeticSelectedStampSynthesis
 ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticProjectedRawInput ArithmeticDevelopedIndexedRank ArithmeticDevelopedIndexedStamp
 ArithmeticFusedSymbolicClassifierRank ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticRankedRedexProgram.
Module ArithmeticDevelopedIndexedClassifier.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation srt:=(unary TSort). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation lk:=ArithmeticTypedEnvironmentSyntax.lookup. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frm S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation model0 W R:=(model W R(Succ W)). Local Abbreviation ranked:=ArithmeticFusedSymbolicClassifierRank.ranked.
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel. Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition choose G X S n k C D T c u V b i Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(track:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))
 (cut:derives G(Le k n))
 (go:forall J f l h a z,mv G J f->
 derives J(payload(ren f X)(Succ(rn f n))(rn f C)(rn f T)Zero l h)->derives J(sel(obs(ren f X))(selections(ren f X))(Succ(rn f n))(rn f k)(rn f T)l(rn f i))->
 derives J(payload(ren f X)(rn f n)(rn f D)(rn f u)(rn f i)a z)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(arg:=ArithmeticSelectedStampSynthesis.synthesize G X S n D u V b i M F U typed UV).
 eapply(ArithmeticDevelopedIndexedStamp.at_tracked G X S(Succ n)C T c k i Z M F N T0 track (ArithmeticRankStampChildren.num_width G(obs X)b i 1(and_right _ _ _ UV)) (successor_right _ _ _ cut)).
 intros J f l h move body occ.
 pose proof(move _ arg)as ar;rewrite ArithmeticSelectedStampWitness.output_ren in ar.
 eapply open_output;[exact ar|];intros L g more l1 h1 right;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(m:=join _ _ _ _ _ move more). pose(fg:=fun j=>g(f j)). pose(Y:=ren fg X).
 unfold fg in Y;rewrite ArithmeticSelectedStampWitness.ren_comp in right;repeat rewrite rename_term_comp in right.
 pose proof(more _ body)as left;rewrite ArithmeticSelectedStampWitness.payload_ren,ArithmeticSelectedStampWitness.ren_comp in left;cbn [rename_term]in left;repeat rewrite rename_term_comp in left.
 pose proof(more _ occ)as selected;unfold sel in selected;rewrite ArithmeticSelectedStampProgram.selected_rename in selected;cbn [rename_term]in selected;repeat rewrite rename_term_comp in selected.
 assert(same:derives L(sel(obs Y)(selections Y)(Succ(rn fg n))(rn fg k)(rn fg T)(rn g l)(rn fg i))).
 { unfold Y,fg;rewrite <-(ArithmeticSelectedStampWitness.ren_comp X f g). exact selected. }
 exact(go L fg (rn g l)(rn g h)l1 h1 m left same right).
Qed.
Definition at_track G X S n k C D T c u V b i d y W R Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(track:derives G(ArithmeticSelectedDeclarations.tracks(prefixes X)(Succ n)C k i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))
 (cut:derives G(Le k n))(credit:derives G(Le i d))(su:sc G n u)(sy:sc G n y)(mr:derives G(model0 W R))(sub:derives G(fact R(Succ W)Substitute[k;u;T;y]))
 (go:forall J f,mv G J f->ranked J(rn f d)(rn f n)(rn f y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(choose G X S n k C D T c u V b i Z M F N T0 track U typed UV cut).
 intros L fg l h l1 h1 m left same right;pose(Y:=ren fg X).
 eapply(ArithmeticDevelopedIndexedRank.at_marks L Y Y (rn fg n)(rn fg k)(rn fg C)(rn fg D)(rn fg u)(rn fg T)l h l1 h1(rn fg i)(rn fg d)(rn fg y)(rn fg W)(rn fg R)_
 ltac:(lift m M ArithmeticSelectedStampLeaves.ready_ren)ltac:(lift m M ArithmeticSelectedStampLeaves.ready_ren)left same right (m _ credit)
 (smove _ _ _ _ _ m su)(smove _ _ _ _ _ m sy)ltac:(lift m mr model_rename)ltac:(lift m sub fact_rename)).
 intros E z mz rank;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rank.
 exact(go E _ (join _ _ _ _ _ m mz)rank).
Qed.
Definition at_raw G X S n k C D T c A a u V b i d y W R Z (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(K:derives G(lk(obs X)C k A))(AV:derives G(sorted(obs X)(Succ n)C A a i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))
 (cut:derives G(Le k n))(credit:derives G(Le i d))(su:sc G n u)(sy:sc G n y)(mr:derives G(model0 W R))(sub:derives G(fact R(Succ W)Substitute[k;u;T;y]))
 (go:forall J f,mv G J f->ranked J(rn f d)(rn f n)(rn f y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 exact(at_track G X S n k C D T c u V b i d y W R Z M F N T0 (ArithmeticDevelopedIndexedStamp.declaration G X(Succ n)C k A a i M K AV)
 U typed UV cut credit su sy mr sub go).
Qed.
End ArithmeticDevelopedIndexedClassifier.
Print Assumptions ArithmeticDevelopedIndexedClassifier.at_raw.
