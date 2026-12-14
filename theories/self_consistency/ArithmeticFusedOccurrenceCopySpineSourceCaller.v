(** A retained signed application provides the physical operator
    route except when its original terminal declaration is precisely
    the captured binder. That branch carries the actual shifted operand
    at the head of the output spine. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticRankedRedexProgram ArithmeticBinaryConstructors ArithmeticRankedCompactRows ArithmeticUniformRankedNodes ArithmeticUniformSweepBetaSource ArithmeticLiftedPassRows
 ArithmeticOccurrenceCopyDescent ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticFusedSelectedSpineLeaf ArithmeticFusedSelectedTypedMark
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMarkView ArithmeticFusedOccurrenceCopySpineDeclaration ArithmeticFusedOccurrenceCopySpineSource
 ArithmeticFusedOccurrenceCopySpineCaller ArithmeticFusedOccurrenceCopyOperatorCases ArithmeticFusedOccurrenceCopyActiveLayer ArithmeticFusedOccurrenceCopyOperatorView
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyRequests.
Module ArithmeticFusedOccurrenceCopySpineSourceCaller.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation app:=(binary TApp). Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation found:=ArithmeticFusedOccurrenceCopySpineDeclaration.found. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation table:=ArithmeticFusedSelectedTypedMarkTable.model.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation grant:=ArithmeticFusedOccurrenceCopySpineDemand.motive.
Local Abbreviation fixed:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation loc:=ArithmeticFusedOccurrenceCopyActiveLayer.location. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation carrier:=ArithmeticFusedOccurrenceCopySpineDemand.carrier. Local Abbreviation fields:=ArithmeticFusedOccurrenceCopyOperatorCases.fields. Local Abbreviation handled:=ArithmeticFusedOccurrenceCopySpineCaller.handled.
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Theorem operator G X Z n D B f x T l(M:derives G(ready X))(S:derives G(table X Z))(B0:derives G(Le f B))(R:derives G(row X Z n D(app f x)T l)):derives G(found X n D B f).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkView.application;[exact S|exact R|];intros J g o mv eq orig left right;rewrite ArithmeticFusedOccurrenceCopySpineDeclaration.found_ren.
 pose proof(mv _ M)as m;rewrite ArithmeticSelectedStampLeaves.ready_ren in m.
 pose proof(mv _ S)as tb;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in tb.
 eapply or_elim;[exact(ArithmeticFusedSelectedSpineLeaf.leaf_or_app J(ren g X)(rn g n)(rn g D)(rn g f)(rn g x)(rn g T)o m orig)|eapply ArithmeticFusedOccurrenceCopySpineDeclaration.at_variable;[apply here|apply under;exact(mv _ B0)]|].
 pose proof(all_elim J _ (rn g f)(ArithmeticFusedOccurrenceCopySpineSource.rows J(ren g X)(rn g Z)(rn g n)(rn g D)(rn g B)m tb))as lines;rewrite ArithmeticFusedOccurrenceCopySpineSource.prop_inst in lines.
 eapply ArithmeticFusedOccurrenceCopySpineSource.use;[apply under;exact lines|apply under;exact(mv _ B0)|apply here|apply under;exact left].
Qed.
Theorem active G Q X Z D T p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g
 (F:frame G p old s d r P)(M:derives G(cm cb))(L:loc G(fixed(grant Q))p cb P s r false v z f x j i fl xl cap fg fh xg xh k y l g)
 (source:derives G(ready X))(chart:derives G(table X Z))(signed:derives G(row X Z(Succ(z 1))D(app f x)T(mark j fl xl)))
 (next:handled G Q X(Succ(z 1))D p cb(fields z k y l g f fl cap fg fh v)xg j):
 ArithmeticFusedOccurrenceCopyActiveLayer.route G(fixed(grant Q))p false v z f x j i fl xl xg.
Proof.
 pose(cell:=ArithmeticFusedOccurrenceCopyOperatorCases.from_application G(grant Q)p cb P s r old d v z f x j i fl xl cap fg fh xg xh k y l g F M L).
 pose(prev:=ArithmeticFusedOccurrenceCopyOperatorView.previous _ _ _ _ _ _ _ _ _ cell);pose(fits:=transitive G _ _ _ (ArithmeticRankedCompactRows.field G(pars p)_ _ _ _ _ _ 2 prev)(ArithmeticLiftedPassRows.rank_room G p)).
 pose(head:=operator G X Z(Succ(z 1))D(carrier p)f x T(mark j fl xl)source chart fits signed).
 apply imp_intro;apply under;eapply(ArithmeticFusedOccurrenceCopySpineCaller.at_declaration G Q X(Succ(z 1))D p cb P s r old d(fields z k y l g f fl cap fg fh v)xg j cell source head next).
Qed.
End ArithmeticFusedOccurrenceCopySpineSourceCaller.
Print Assumptions ArithmeticFusedOccurrenceCopySpineSourceCaller.active.
