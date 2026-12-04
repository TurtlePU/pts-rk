(** The actual child request at the retained slot. Register t 8 names the
    weakened operand certificate; the old body proof is the physical a 8. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFusedSymbolicVectorClock
 ArithmeticPairSquaring ArithmeticSourceStageSelection ArithmeticDomainSyntax.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services Abstraction Binder AbstractionView LambdaRule.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation st:=Abstraction.state.
Definition type_shift p (w t:env):=LookupBanks.rows(bank p)8 Shift[Zero;w 7;t 7].
Record evidence G p a w t :Type:=Evidence {
 shape:derives G(shapes a w t);
 wire:derives G(wires p a w t);
 physical:derives G(shifts p a w t);
 classifier:derives G(type_shift p w t);
 square:le G(t 8)(ArithmeticPairSquaring.square(w 9));
 request:derives G(Invariant.request p(body_row a)(st a w t));
 reached:derives G(Request.test State.formula p(body_row a)(st a w t));
 visible:forall i,i<14->i<>9->le G(st a w t i)(p 25)
}.
Arguments shape {_ _ _ _ _}. Arguments wire {_ _ _ _ _}. Arguments physical {_ _ _ _ _}.
Arguments classifier {_ _ _ _ _}. Arguments square {_ _ _ _ _}. Arguments request {_ _ _ _ _}.
Arguments reached {_ _ _ _ _}. Arguments visible {_ _ _ _ _}.
Record data G p a w t:Type:=Data {parent:LambdaRule.packet G p a w; observed:evidence G p a w t}.
Arguments parent {_ _ _ _ _}. Arguments observed {_ _ _ _ _}.
Definition receive G p a w Z:=forall J f,moves G J f->forall t,evidence J(act f p)(act f a)(act f w)t->
 derives J(rename_formula f Z).

Definition template:=Invariant.request(fun i=>Var(23+i))(fun i=>Var(16+i))Var.
Lemma literal p x w:Request.test template p x w=Invariant.request p x w.
Proof. unfold Request.test,template,ArithmeticFusedSymbolicVectorClock.value;rewrite Invariant.request_sub;reflexivity. Qed.

Lemma indices a a' w w' t (A:forall i,a i=a' i)(W:forall i,w i=w' i):
 (forall i,body_row a i=body_row a' i)*(forall i,st a w t i=st a' w' t i).
Proof.
 split;intro i;unfold body_row,child_fields,TypingInduction.regs,st,Abstraction.state;
 repeat rewrite A;repeat rewrite W;reflexivity.
Qed.
Lemma reindex G p a w p' a' w' t
 (P:forall i,p i=p' i)(A:forall i,a i=a' i)(W:forall i,w i=w' i)
 (source:evidence G p a w t):evidence G p' a' w' t.
Proof.
 destruct source as [sh wi ph cl sq req live vis].
 destruct(indices a a' w w' t A W)as [body state].
 assert(test:forall R,Request.test R p(body_row a)(st a w t)=Request.test R p'(body_row a')(st a' w' t)).
 { intros;apply Request.test_ext;auto. }
 constructor.
 - unfold shapes in sh|-*;repeat rewrite A in sh;repeat rewrite W in sh;exact sh.
 - unfold wires,LookupBanks.rows,bank in wi|-*;repeat rewrite P in wi;repeat rewrite A in wi;repeat rewrite W in wi;exact wi.
 - unfold shifts,LookupBanks.rows,bank in ph|-*;repeat rewrite P in ph;repeat rewrite A in ph;repeat rewrite W in ph;exact ph.
 - unfold type_shift,LookupBanks.rows,bank in cl|-*;repeat rewrite P in cl;repeat rewrite W in cl;exact cl.
 - rewrite <-W;exact sq.
 - rewrite <-literal,<-test,literal;exact req.
 - rewrite <-test;exact live.
 - intros;rewrite <-state,<-P;auto.
Qed.
Lemma move G J f p a w Z (m:moves G J f)(go:receive G p a w Z):
 receive J(act f p)(act f a)(act f w)(rename_formula f Z).
Proof.
 intros I j mv t data0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply(go I _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv)t).
 eapply reindex;[| | |exact data0];intro i;apply ArithmeticEquality.rename_term_comp.
Qed.

Lemma old_child G p a w t (site:data G p a w t):derives G(TypingInduction.judgment p(body_row a)).
Proof. exact(snd(fst(parent site))). Qed.
Lemma operand G p a w t (site:data G p a w t):derives G(Invariant.operand p(st a w t)).
Proof.
 pose(h:=request(observed site));exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ h))))).
Qed.
Print Assumptions operand.
