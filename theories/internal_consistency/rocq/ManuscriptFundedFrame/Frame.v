(** A live frame records its raw destination context. A binder can extend
    that context, and borrowing the operand can reuse the same judgment. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require CutFrames CutCodomain CutRequests CutSpine.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticCallSyntax ArithmeticFormulaActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation st:=subst_term.
Definition data(e:env) d D m:=And(fact(e 6)(Succ(e 5))Natural[d;m])(fact(e 6)(Succ(e 5))Context[m;D]).
Definition witness:=data(tailvars 3)(Var 1)(Var 2)(Var 0).
Definition valid(e:env) d D:=locals 1(e 5)witness[d;D]e.
Lemma data_sub e d D m f:subst_formula f(data e d D m)=data(mapped(st f)e)(st f d)(st f D)(st f m).
Proof. unfold data;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma literal e d D m:RoundLogic.call witness[m;d;D]e=data e d D m.
Proof. unfold RoundLogic.call,witness;rewrite data_sub;reflexivity. Qed.
Lemma valid_sub e d D f:subst_formula f(valid e d D)=valid(mapped(st f)e)(st f d)(st f D).
Proof. unfold valid;rewrite locals_sub;reflexivity. Qed.
Lemma validate G e d D m (num:derives G(fact(e 6)(Succ(e 5))Natural[d;m]))
 (ctx:derives G(fact(e 6)(Succ(e 5))Context[m;D])):derives G(valid e d D).
Proof. eapply(RoundLogic.introduce G 1 _ witness[d;D]e(fun _=>m));[intros;exact(Workspace.field _ _ _ _ _ 1 num)|].
 change(derives G(RoundLogic.call witness[m;d;D]e));rewrite literal;exact(and_intro _ _ _ num ctx). Qed.
Definition layout mode (e w:env) tape j y seed:=And(CutFrames.layout mode e w tape j y seed)(valid e(w 2)(w 3)).
Definition template mode:=layout mode (tailvars 23)Var(Var 19)(Var 20)(Var 21)(Var 22).
Definition opened mode:=locals 19(Var 4)(template mode)[Var 0;Var 1;Var 2;Var 3](tailvars 4).
Definition rel:=CutCodomain.relation opened.
Lemma layout_sub mode e w tape j y seed f:subst_formula f(layout mode e w tape j y seed)=
 layout mode(mapped(st f)e)(mapped(st f)w)(st f tape)(st f j)(st f y)(st f seed).
Proof. unfold layout;cbn [subst_formula];rewrite CutFrames.layout_sub,valid_sub;reflexivity. Qed.
Lemma packet mode e w tape j y seed:RoundLogic.call(template mode)(front 19 w++[tape;j;y;seed])e=layout mode e w tape j y seed.
Proof. unfold RoundLogic.call,template;rewrite layout_sub;reflexivity. Qed.
Lemma opened_at mode e tape j y seed:RoundLogic.call(opened mode)[tape;j;y;seed]e=locals 19(e 0)(template mode)[tape;j;y;seed]e.
Proof. unfold RoundLogic.call at 1;unfold opened;rewrite locals_sub;reflexivity. Qed.
Theorem request G mode e w tape j y seed m (fits:forall i,i<19->derives G(Le(w i)(e 0)))
 (trace:derives G(CutFrames.traces mode e w tape seed))(syntax:derives G(CutFrames.syntax mode e w j y))
 (num:derives G(fact(e 6)(Succ(e 5))Natural[w 2;m]))(ctx:derives G(fact(e 6)(Succ(e 5))Context[m;w 3])):
 derives G(CutRequests.match_frame rel mode e tape j y seed).
Proof.
 assert(p:derives G(RoundLogic.call(opened mode)[tape;j;y;seed]e)).
 { rewrite opened_at;eapply(RoundLogic.introduce _ 19 _ _ _ _ w fits);rewrite packet.
   exact(and_intro _ _ _ (and_intro _ _ _ trace syntax)(validate G e _ _ m num ctx)). }
 destruct mode;[apply or_right|];exact p.
Qed.
Lemma bounded_opened mode:bounded(opened mode).
Proof.
 apply locals_bounded;unfold template,layout;apply bounded_and.
 - destruct mode;unfold CutFrames.layout,CutFrames.traces,CutFrames.syntax,CutSpine.act_term;
   repeat first[apply CutSpine.path_small|apply ArithmeticOffsetShiftProgram.fact_bounded|apply fact_bounded|apply bounded_and|apply bounded_or|constructor].
 - apply locals_bounded;unfold witness,data;apply bounded_and;apply fact_bounded.
Qed.
Print Assumptions request.
