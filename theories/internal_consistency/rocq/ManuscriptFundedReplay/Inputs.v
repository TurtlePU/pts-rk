(** Keep the two original numeral witnesses at their original raw width
    across the whole replay. Geometry and fees name the prescribed tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFormationGraph Require CutFrames.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedSource Require Fees.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Definition template:=Original.data(tailvars 2)(Var 0)(Var 1).
Definition packet(e:env):=locals 2(e 1)template[]e.
Lemma data_sub e n g f:subst_formula f(Original.data e n g)=Original.data(mapped(st f)e)(st f n)(st f g).
Proof. unfold Original.data;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma literal e n g:RoundLogic.call template[n;g]e=Original.data e n g.
Proof. unfold RoundLogic.call,template;rewrite data_sub;reflexivity. Qed.
Lemma packet_sub e f:subst_formula f(packet e)=packet(mapped(st f)e).
Proof. unfold packet;rewrite locals_sub;reflexivity. Qed.
Lemma small e:bounded(packet e).
Proof. apply locals_bounded;unfold template,Original.data;repeat first[apply fact_bounded|apply bounded_and]. Qed.
Lemma put G e n g (data:derives G(Original.data e n g)):derives G(packet e).
Proof.
 pose(nr:=and_left _ _ _ data);pose(gr:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ data)))).
 eapply(RoundLogic.introduce G 2 _ template [] e (fields[n;g](fun _=>Zero))).
 - intros [|[|i]] hi;try lia;first[exact(Workspace.field _ _ _ _ _ 1 nr)|exact(Workspace.field _ _ _ _ _ 1 gr)].
 - change(derives G(RoundLogic.call template[n;g]e));rewrite literal;exact data.
Qed.
Lemma read G e Z(got:derives G(packet e))
 (use:forall J f,mv G J f->forall n g,derives J(Original.data(act f e)n g)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(RoundLogic.eliminate G 2 _ template [] e Z got);intros J f m v bounds data.
 change(derives J(RoundLogic.call template[v 0;v 1](act f e)))in data;rewrite literal in data;exact(use _ _ m _ _ data).
Qed.
Definition ambient(e:env):=And(CutFrames.geometry e)(And(Fees.conditions e)(packet e)).
Lemma applied e:subst_formula e(ambient Var)=ambient e.
Proof. unfold ambient;cbn[subst_formula];rewrite CutFrames.geometry_sub,Fees.applied,packet_sub;reflexivity. Qed.
Lemma geom_ren e f:rename_formula f(CutFrames.geometry e)=CutFrames.geometry(act f e).
Proof. replace (CutFrames.geometry e) with (subst_formula e(CutFrames.geometry Var)) by (rewrite CutFrames.geometry_sub;reflexivity). rewrite ArithmeticFormulaActions.rename_subst_formula,CutFrames.geometry_sub;reflexivity. Qed.
Print Assumptions small.
Print Assumptions read.
