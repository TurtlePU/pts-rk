(** Syntax-only frames for simultaneous traversal under younger binders.
    One tape digit records both contexts and depth codes and the current
    replacement (cut) or the constant offset (weakening). The fixed operand
    certificate is absent from every tape digit. *)
From Stdlib Require Import List Lia.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftProgram ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTableAppend ArithmeticContextInsertionSyntax ArithmeticTypedVariable ArithmeticDigitSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation st:=subst_term.
Local Abbreviation rr e op xs:=(fact(e 6)(Succ(e 5))op xs).
Local Abbreviation ext:=(binary GExtend).
Definition word (e:env):=Workspace.price(e 7).
Definition state n D m E u:=codes[n;D;m;E;u].
Definition tip (v:env):=state(v 0)(v 1)(v 2)(v 3)(v 4).
Definition cut_base (e:env):=state(e 15)(ext(e 13)(e 14))(e 12)(e 13)(e 16).
Definition act_term (cut:bool)(e:env) k u a b:=
 if cut then rr e Substitute[k;u;a;b] else ArithmeticOffsetShiftProgram.fact(e 20)(Succ(e 19))k u a b.
Definition next (v:env):=state(v 7)(ext(v 1)(v 10))(v 8)(ext(v 3)(v 11))(v 9).
(* The tip remembers donor-side provenance even in a later weakening
   request, where the old cut context is no longer the active source label. *)
Definition bound_fields (e v:env) x:=And(Eq(tip v)x)(And(Le(v 0)(e 1))(Le(v 1)(e 1))).
Definition bound_template:=bound_fields(tailvars 6)Var(Var 5).
Definition certified (e:env)x:=locals 5(e 7)bound_template[x]e.
Lemma bound_sub e v x l:subst_formula l(bound_fields e v x)=bound_fields(mapped(st l)e)(mapped(st l)v)(st l x).
Proof. unfold bound_fields,tip,state;cbn[subst_formula];rewrite RuleGraph.list_sub;reflexivity. Qed.
Lemma bound_at e v x:RoundLogic.call bound_template(front 5 v++[x])e=bound_fields e v x.
Proof. unfold RoundLogic.call,bound_template;rewrite bound_sub;reflexivity. Qed.
Lemma certified_sub e x l:subst_formula l(certified e x)=certified(mapped(st l)e)(st l x).
Proof. unfold certified;rewrite locals_sub;reflexivity. Qed.
Lemma certified_small e x:bounded(certified e x).
Proof. apply locals_bounded;unfold bound_template,bound_fields;repeat constructor. Qed.
Theorem certify G e v (fits:forall i,i<5->derives G(Le(v i)(e 7)))
 (n:derives G(Le(v 0)(e 1)))(D:derives G(Le(v 1)(e 1))):derives G(certified e(tip v)).
Proof. eapply(RoundLogic.introduce G 5 _ _ _ _ v fits);rewrite bound_at;exact(and_intro _ _ _ (eq_reflexivity _ _)(and_intro _ _ _ n D)). Qed.
Definition link cut (e v:env) i x y:=And(certified e y)(ArithmeticClauseInvariant.formulas
 [Eq x(tip v);Eq y(next v);rr e Natural[v 0;v 5];rr e Natural[v 7;Succ(v 5)];
  rr e Natural[v 2;v 6];rr e Natural[v 8;Succ(v 6)];
  act_term cut e i(v 4)(v 10)(v 11);if cut then rr e Shift[Zero;v 4;v 9] else Eq(v 4)(v 9)]).
Definition template cut:=link cut(tailvars 15)Var(Var 12)(Var 13)(Var 14).
Definition edge cut (e:env)i x y:=locals 12(word e)(template cut)[i;x;y]e.
Definition edge_code cut:=edge cut(tailvars 3)(Var 0)(Var 1)(Var 2).
Definition path cut (e:env) T base i x:=And(intact(edge_code cut)T(word e)base i x e)(Or(Eq x base)(certified e x)).
Lemma link_sub cut e v i x y l:subst_formula l(link cut e v i x y)=
 link cut(mapped(st l)e)(mapped(st l)v)(st l i)(st l x)(st l y).
Proof. destruct cut;unfold link,tip,next,state,act_term,ArithmeticOffsetShiftProgram.fact;cbn[ArithmeticClauseInvariant.formulas subst_formula];
 rewrite certified_sub,!RuleGraph.list_sub,!fact_subst;cbn[map];rewrite !ArithmeticContextInsertionSyntax.binary_subst;reflexivity. Qed.
Lemma edge_at cut e i x y:RoundLogic.call(edge_code cut)[i;x;y]e=edge cut e i x y.
Proof. unfold RoundLogic.call at 1;unfold edge_code,edge;rewrite locals_sub;reflexivity. Qed.
Lemma link_at cut e v i x y:RoundLogic.call(template cut)(front 12 v++[i;x;y])e=link cut e v i x y.
Proof. unfold RoundLogic.call,template;rewrite link_sub;reflexivity. Qed.
Lemma link_small cut:bounded(template cut).
Proof. destruct cut;unfold template,link,act_term,ArithmeticOffsetShiftProgram.fact;cbn[ArithmeticClauseInvariant.formulas];
 repeat first[apply certified_small|apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma edge_small cut:bounded(edge_code cut).
Proof. apply locals_bounded,link_small. Qed.
Lemma path_small cut e T base i x:bounded(path cut e T base i x).
Proof. unfold path,intact;repeat first[apply certified_small|apply rows_small,edge_small|apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and|apply bounded_or|constructor]. Qed.
Lemma path_sub cut e T base i x l:subst_formula l(path cut e T base i x)=path cut(mapped(st l)e)(st l T)(st l base)(st l i)(st l x).
Proof. unfold path,intact;cbn[subst_formula];rewrite certified_sub,!ArithmeticBoundedDigitSubstitution.bounded_digit_subst,rows_sub;reflexivity. Qed.
Theorem begin_path G cut e base (b:derives G(Le base(word e))):
 derives G(path cut e(ArithmeticTableAppend.append Zero(Succ(word e))Zero base)base Zero base).
Proof. apply and_intro;[apply seed_tape,b|apply or_left,eq_reflexivity]. Qed.
Theorem under_binder G cut e T base i v
 (history:derives G(path cut e T base i(tip v)))
 (before_fit:derives G(Le(tip v)(word e)))(after_fit:derives G(Le(next v)(word e)))
 (fit:forall j,j<12->derives G(Le(v j)(word e)))(syntax:derives G(link cut e v i(tip v)(next v))):
 derives G(path cut e(ArithmeticTableAppend.append T(Succ(word e))(Succ i)(next v))base(Succ i)(next v)).
Proof. apply and_intro;[|apply or_right;exact(and_left _ _ _ syntax)]. eapply RoundPath.advance;[exact(and_left _ _ _ history)|exact before_fit|exact after_fit|].
 rewrite edge_at;eapply(RoundLogic.introduce G 12 _ _ _ _ v fit);rewrite link_at;exact syntax. Qed.
Print Assumptions under_binder.
