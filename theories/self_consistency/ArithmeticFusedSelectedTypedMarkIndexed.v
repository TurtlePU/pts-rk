(** The arbitrary-cutoff classifier and its independent operand receive
    marks from one recursively typed source chart. The caller receives
    the actual selection guard on the chosen classifier mark. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedStampWitness
 ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedDeclarations ArithmeticSelectedStampStorage ArithmeticSelectedStampProgram ArithmeticRankStampChildren
 ArithmeticRankStampWitness ArithmeticInductionSyntax ArithmeticDomainDeductions ArithmeticDomainSyntax ArithmeticArgumentPruning ArithmeticTypingShiftSetup ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses
 ArithmeticFusedSelectedTypedMarkWitness ArithmeticFusedSelectedTypedMarkInduction ArithmeticFusedSelectedTypedMarkJoin ArithmeticFusedSelectedTypedMarkTyping ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkSynthesis.
Module ArithmeticFusedSelectedTypedMarkIndexed.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation frm S X:=(ArithmeticSelectedDeclarationHead.inputs S(prefixes X)(obs X)). Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation srt:=(unary TSort).
Local Abbreviation tracks:=ArithmeticSelectedDeclarations.tracks. Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Local Abbreviation model:=ArithmeticFusedSelectedTypedMarkTable.model. Local Abbreviation signed:=ArithmeticFusedSelectedTypedMarkWitness.signed.
Local Abbreviation output:=ArithmeticFusedSelectedTypedMarkWitness.output. Local Abbreviation prior:=ArithmeticFusedSelectedTypedMarkInduction.prior.
Theorem choose G X S n k C D T c u V b i result (M:derives G(ready X))(F:derives G(frm S X))
 (N:derives G(nf(obs X)(Succ n)T))(T0:derives G(ty(obs X)(Succ n)C T(srt c)))(tr:derives G(tracks(prefixes X)(Succ n)C k i))
 (U:derives G(nf(obs X)n u))(typed:derives G(ty(obs X)n D u V))(UV:derives G(sorted(obs X)n D V b i))(cut:derives G(Le k n))
 (go:forall J f Z l h a z,mv G J f->derives J(model(ren f X)Z)->
 derives J(signed(ren f X)Z(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c))Zero l h)->
 derives J(sel(obs(ren f X))(selections(ren f X))(Succ(rn f n))(rn f k)(rn f T)l(rn f i))->
 derives J(signed(ren f X)Z(rn f n)(rn f D)(rn f u)(rn f V)(rn f i)a z)->derives J(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticFusedSelectedTypedMarkTable.fresh G X)|].
 match goal with |-derives (?A::?K) _=>pose(move:=ArithmeticSourceModelWitnesses.under_binder G A);pose(J:=A::K);pose proof(and_right _ _ _ (here K A))as table end.
 pose(f:=Datatypes.S);pose(Y:=ren f X);pose(S0:=ArithmeticTypingShiftSetup.rename_parameters f S);pose(Z:=Var 0).
 pose proof(move _ M)as mm;rewrite ArithmeticSelectedStampLeaves.ready_ren in mm;pose proof(move _ F)as source;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in source.
 pose proof(move _ N)as normal;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in normal;pose proof(move _ T0)as tt0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tt0.
 pose proof(move _ U)as un;rewrite ArithmeticHereditaryNormalSyntax.normal_rename in un;pose proof(move _ typed)as ut;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in ut.
 pose proof(move _ UV)as us;rewrite ArithmeticWorkerBodyLabelledLambda.sorted_rename in us.
 pose(rows:=ArithmeticFusedSelectedTypedMarkSynthesis.rows J Y S0 Z table mm source).
 assert(left:derives J(output Y Z(Succ(rn f n))(rn f C)(rn f T)(srt(rn f c))Zero)).
 { eapply(ArithmeticFusedSelectedTypedMarkTyping.top J Y Z(Succ(rn f T)));[|apply reflexive|exact normal|exact tt0].
   unfold prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under;exact(ArithmeticDomainDeductions.fresh_all J _ rows). }
 pose(right:=ArithmeticFusedSelectedTypedMarkSynthesis.synthesize J Y S0 Z(rn f n)(rn f D)(rn f u)(rn f V)(rn f b)(rn f i)table mm source un ut us).
 pose(width:=(fst(ArithmeticRankStampChildren.top_input G(obs X)(Succ n)C T c N T0))0 ltac:(lia)).
 pose(bound:=successor_right _ _ _ cut);pose(limit:=transitive _ _ _ _ bound width);pose(credit:=ArithmeticRankStampChildren.num_width G(obs X)b i 1(and_right _ _ _ UV)).
 eapply ArithmeticFusedSelectedTypedMarkJoin.pair;[exact left|exact right|];intros K g l h a z mk lhs rhs.
 pose(joined:=ArithmeticSourceStageSelection.compose G J K f g move mk);pose(fg:=fun j=>g(f j)).
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 change(derives K(signed(ren g Y)(rn g Z)(Succ(rn g(rn f n)))(rn g(rn f C))(rn g(rn f T))(rn g(srt(rn f c)))Zero l h))in lhs.
 unfold Y in lhs,rhs;rewrite ren_comp,ArithmeticArgumentPruning.unary_rename in lhs;repeat rewrite rename_term_comp in lhs;rewrite ren_comp in rhs;repeat rewrite rename_term_comp in rhs.
 eapply(go K fg(rn g Z)l h a z joined);[|exact lhs| |exact rhs].
 - pose proof(mk _ table)as tb;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren,ren_comp in tb;exact tb.
 - eapply ArithmeticSelectedStampWitness.choose;[do 2 eapply and_right;eapply and_left;exact lhs|exact(joined _ limit)|exact(joined _ credit)|exact(joined _ bound)|].
   pose proof(joined _ tr)as r;rewrite ArithmeticSelectedDeclarations.tracks_ren in r;exact r.
Qed.
End ArithmeticFusedSelectedTypedMarkIndexed.
Print Assumptions ArithmeticFusedSelectedTypedMarkIndexed.choose.
