(** A surviving variable on a borrowed operand's weakening tape. Both the
    compact target context and the offset lookup work tables are local. *)
From ManuscriptFundedWeakLookup Require Import Survivor Scratch Funds.
From ManuscriptFormationGraph Require CutFrames CutSpine CutBranches.
From ManuscriptFundedEntrance Require Original.
From ManuscriptCutScope Require Tip.
From ManuscriptCutOffset Require Price.
From PTSrk.SelfConsistency Require Import ArithmeticIndexOffset ArithmeticTypedSourceApplicationRules.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation rn:=rename_term.
Local Abbreviation old e:= (fact(e 2)(Succ(e 1))). Local Abbreviation recv e:=(fact(e 6)(Succ(e 5))).
Lemma trace_ren e w T seed f:rename_formula f(CutFrames.traces false e w T seed)=
 CutFrames.traces false(act f e)(act f w)(rn f T)(rn f seed).
Proof.
 unfold CutFrames.traces;cbn [rename_formula];rewrite !Tip.path_ren.
 unfold CutSpine.cut_base,CutSpine.state,CutSpine.tip;rewrite !ArithmeticTypedSourceApplicationRules.codes_rename;
 cbn [map];rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity.
Qed.
Lemma data_ren e n g f:rename_formula f(Original.data e n g)=Original.data(act f e)(rn f n)(rn f g).
Proof. unfold Original.data;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.

Theorem at_tip G e w T seed n0 g n m i j A Y
 (setup:derives G(CutBranches.setup e))(geo:derives G(CutFrames.geometry e))
 (low:derives G(Le(it 1024(e 1))(e 7)))(high:derives G(Le(it 1024(e 7))(e 5)))
 (initial:derives G(Original.data e n0 g))(tr:derives G(CutFrames.traces false e w T seed))
 (depth:derives G(old e Natural[w 0;n]))(ctx:derives G(old e Context[n;w 1]))
 (lk:derives G(old e Lookup[w 1;i;A]))(current:derives G(recv e Natural[w 2;m]))
 (dest:derives G(recv e Context[m;w 3]))(image:derives G(CutSpine.act_term false e(w 5)(w 4) A Y))
 (index:derives G(ArithmeticIndexOffset.offset(w 5)(w 4)i j)):derives G(recv e Lookup[w 3;j;Y]).
Proof.
 pose(dst:=and_left _ _ _(and_left _ _ _ setup)).
 pose(room:=transitive _ _ _ _(Price.scheduled G(e 1))(transitive _ _ _ _ low(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G(e 7))high))).
 eapply(Scratch.models G(e 1)(e 5)(e 6)(e 7)_ dst room);intros J f mv M v small bank.
 rewrite fact_rename.
 eapply(Survivor.from_models J(act f e)(act f w)(rn f T)(rn f seed)(rn f n0)(rn f g)(rn f n)(rn f m)(rn f i)(rn f j)(rn f A)(rn f Y)v M).
 - pose proof(mv _ setup)as s;rewrite CutBranches.setup_ren in s;exact s.
 - pose proof(mv _ geo)as s;rewrite Tip.geometry_ren in s;exact s.
 - pose proof(mv _ low)as s;cbn [rename_formula]in s;rewrite ArithmeticTermTowerBounds.iterate_rename in s;exact s.
 - pose proof(mv _ high)as s;cbn [rename_formula]in s;rewrite ArithmeticTermTowerBounds.iterate_rename in s;exact s.
 - pose proof(mv _ initial)as s;rewrite data_ren in s;exact s.
 - pose proof(mv _ tr)as s;rewrite trace_ren in s;exact s.
 - pose proof(mv _ depth)as s;rewrite fact_rename in s;exact s.
 - pose proof(mv _ ctx)as s;rewrite fact_rename in s;exact s.
 - pose proof(mv _ lk)as s;rewrite fact_rename in s;exact s.
 - pose proof(mv _ current)as s;rewrite fact_rename in s;exact s.
 - pose proof(mv _ dest)as s;rewrite fact_rename in s;exact s.
 - pose proof(mv _ image)as s;unfold CutSpine.act_term in s;rewrite ArithmeticOffsetShiftProgram.fact_rename in s;exact s.
 - pose proof(mv _ index)as s;rewrite ArithmeticIndexOffset.offset_rename in s;exact s.
 - exact small.
 - exact bank.
Qed.
Print Assumptions at_tip.
