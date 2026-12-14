(** A physical operator retained as a lambda by active substitution
    answers every incoming query from its two actual rank rows. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedOccurrenceInduction
 ArithmeticUniformRankedNodes ArithmeticUniformStampObservers ArithmeticSelectedStampProgram ArithmeticUniformSweepBetaSource ArithmeticUniformSweepBeta
 ArithmeticOffsetSubstitutionSetup ArithmeticOccurrenceCopyDescent ArithmeticFusedOccurrenceCopyActiveSite ArithmeticFusedOccurrenceCopyOperand ArithmeticFusedOccurrenceCopyActiveBinder
 ArithmeticFusedOccurrenceCopyActiveLambda ArithmeticFusedOccurrenceCopyLambdaRows ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyShiftQuery
 ArithmeticFusedOccurrenceCopyShiftReconstruction ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopyOperatorView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation rn:=rename_term. Local Abbreviation fs:=(nat->term). Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rp:=ArithmeticOffsetSubstitutionSetup.rename_parameters.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation obs:=ArithmeticUniformStampObservers.models. Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars.
Local Abbreviation cm:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation sel:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation guards:=ArithmeticUniformStampObservers.guard_size. Local Abbreviation action:=ArithmeticFusedOccurrenceCopyOperand.action. Local Abbreviation args:=ArithmeticFusedOccurrenceCopyOperand.extras.
Local Abbreviation settings:=ArithmeticFusedOccurrenceCopyActiveSite.settings. Local Abbreviation motive:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation key:=ArithmeticFusedOccurrenceCopyRequests.key.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation view:=ArithmeticFusedOccurrenceCopyLambdaRows.view.
Local Abbreviation term_of:=ArithmeticFusedOccurrenceCopyLambdaRows.term_of. Local Abbreviation label_of:=ArithmeticFusedOccurrenceCopyLambdaRows.label_of.
(** Fields 0--4 are destination depth, cutoff, operand, operand label and
    grade. Fields 5--8 are the old and new operator/label pairs. Fields
    9--14 are their two actual rank indices, grades and flags. *)
Record cell G p cb P (s r:fs) old d(w:fs):=Cell{
 beta:frame G p old s d r P;
 tables:derives G(cm cb);
 offset:derives G(action(settings 6 p cb(args P(s 1)(r 6)(r 7)(s 7)))(w 1)(w 0)(w 2)(w 3)(w 4)Zero);
 selector:derives G(sel(p 9)(guards p)(Succ(w 0))(w 1)(w 5)(w 6)(w 4));
 copy:derives G(move cb(w 1)(w 2)(w 3)(w 5)(w 6)(w 7)(w 8));
 previous:derives G(entry(pars p)(w 9)(Succ(w 0))(w 5)(w 6)(w 10)(w 11));
 current:derives G(entry(pars p)(w 12)(w 0)(w 7)(w 8)(w 13)(w 14))
}.
Definition lift G p cb P s r old d w K f(mv:ext G K f)(C:cell G p cb P s r old d w):
 cell K(ren f p)(ren f cb)(rp f P)(ren f s)(ren f r)old(rn f d)(ren f w).
Proof.
 destruct C as [F M on lex cp src tgt];constructor;[eapply ArithmeticUniformSweepBeta.lift;[exact mv|exact F]| | | | | |].
 - pose proof(mv _ M)as e;rewrite ArithmeticOccurrenceCopyDescent.models_ren in e;exact e.
 - pose proof(mv _ on)as e;rewrite ArithmeticFusedOccurrenceCopyActiveBinder.offset_ren in e;exact e.
 - pose proof(mv _ lex)as e;rewrite ArithmeticSelectedStampProgram.selected_rename,ArithmeticUniformStampObservers.guard_ren in e;exact e.
 - pose proof(mv _ cp)as e;rewrite ArithmeticOccurrenceCopyDescent.move_ren in e;exact e.
 - pose proof(mv _ src)as e;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in e;exact e.
 - pose proof(mv _ tgt)as e;rewrite ArithmeticFusedOccurrenceCopyShiftReconstruction.ent_ren in e;exact e.
Defined.
Definition at_views G Q p cb P s r old d w o z i j(C:cell G p cb P s r old d w)
 (before:view G(pars p)(Succ(w 0))(w 5)(w 6)o)(after:view G(pars p)(w 0)(w 7)(w 8)z)
 (q:derives G(key(motive Q)true p(Succ(w 0))(w 5)(w 6)i j)):derives G(key(motive Q)true p(w 0)(w 7)(w 8)i j).
Proof.
 destruct C as [F M on lex cp src dst];destruct before as [et el top ann body];destruct after as [eu ea rt an bd].
 eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[apply symmetry;exact eu|apply symmetry;exact ea|apply eq_reflexivity|apply eq_reflexivity|].
 eapply(ArithmeticFusedOccurrenceCopyActiveLambda.at_rows G Q p cb s r P old d(w 0)(w 1)(w 2)(w 3)(w 4)(o 2)(o 3)(o 11)(o 10)(o 4)(o 5)(z 2)(z 3)(z 11)(z 10)(z 4)(z 5)i j(o 0)(o 7)(o 9)(z 0)(z 6)(z 8)(z 7)(z 9)(Succ Zero));
 [exact F|exact M|exact on| | |exact body|exact rt|exact an|exact bd|].
 - eapply ArithmeticFactTransport.transport;[|exact lex];repeat first[split|apply eq_reflexivity|exact et|exact el|exact tt].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];
   repeat first[split|apply eq_reflexivity|exact et|exact el|exact eu|exact ea|exact tt].
 - eapply ArithmeticFusedOccurrenceCopyRequests.move_key;[exact et|exact el|apply eq_reflexivity|apply eq_reflexivity|exact q].
Defined.
Theorem retained G Q p cb P s r old d w i j(C:cell G p cb P s r old d w)(oldhead:derives G(shape true(w 5)))(newhead:derives G(shape true(w 7)))
 (q:derives G(key(motive Q)true p(Succ(w 0))(w 5)(w 6)i j)):derives G(key(motive Q)true p(w 0)(w 7)(w 8)i j).
Proof.
 pose(F:=beta _ _ _ _ _ _ _ _ _ C);pose(m:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ F))).
 eapply ArithmeticFusedOccurrenceCopyLambdaRows.uniform;[exact m|exact(previous _ _ _ _ _ _ _ _ _ C)|exact oldhead|].
 intros K f o mv before;unfold key;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose(cc:=lift G p cb P s r old d w K f mv C);pose proof(mv _ newhead)as nh;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in nh.
 pose(ff:=beta _ _ _ _ _ _ _ _ _ cc);pose(mm:=and_left _ _ _ (and_right _ _ _ (ArithmeticUniformSweepBetaSource.observers _ _ _ _ _ _ _ ff))).
 eapply ArithmeticFusedOccurrenceCopyLambdaRows.uniform;[exact mm|exact(current _ _ _ _ _ _ _ _ _ cc)|exact nh|].
 intros J h z step after;rewrite ArithmeticRankedOccurrenceInduction.test_rename.
 pose(at0:=lift _ _ _ _ _ _ _ _ _ J h step cc);pose(source:=ArithmeticFusedOccurrenceCopyLambdaRows.lift K(ren f p)_ _ _ _ J h step before).
 pose proof(mv _ q)as oldq;unfold key in oldq;rewrite ArithmeticRankedOccurrenceInduction.test_rename in oldq.
 pose proof(step _ oldq)as ask;rewrite ArithmeticRankedOccurrenceInduction.test_rename in ask.
 exact(at_views J Q(ren h(ren f p))(ren h(ren f cb))(rp h(rp f P))(ren h(ren f s))(ren h(ren f r))old(rn h(rn f d))(ren h(ren f w))(ren h o)z(rn h(rn f i))(rn h(rn f j)) at0 source after ask).
Qed.
End ArithmeticFusedOccurrenceCopyOperatorView.
Print Assumptions ArithmeticFusedOccurrenceCopyOperatorView.retained.
