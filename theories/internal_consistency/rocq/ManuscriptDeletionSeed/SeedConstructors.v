(** Lambda consumes the original extended WF of its typed body. Application
    consumes the two recursive witnesses at the very same receiving width. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticSubstitutionModelRecovery ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptProbeTelescope Require DomainRow TypedContext.
From ManuscriptErasureScope Require Six.
From ManuscriptDeletionWalk Require ApplicationScope.
From ManuscriptDeletionSeed Require Import SeedRows SeedChoices SeedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Lemma universe G p n a i (F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le(sort a)(base p)))
 (ni:derives G(fact(p 2)(Succ(p 3))Natural[a;i])):derives G(made p n(sort a)).
Proof.
 pose proof(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 ni)(raw_base G p))as aa.
 pose proof(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 ni)(raw_base G p))as ii.
 pose proof(digit _ _ _ F ii)as high;pose proof(include_raw _ _ _ _ F ni)as num;clear ni.
 select_seed high hb hi.
 eapply write;[exact F|exact d|exact s|]. eapply Six.universe;[exact(six _ _ F)| |exact(room _ _ F)|exact num|exact hi];registers.
Qed.
Lemma variable G p n D E c a T g i (F:derives G(funded p))
 (row:derives G(typed(p 0)(p 1)n D E c(var a)T g))(ni:derives G(fact(p 2)(Succ(p 3))Natural[a;i])):
 derives G(made p n(var a)).
Proof.
 pose(d:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 row)(six_base G p)).
 pose(s:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 row)(six_base G p)).
 pose proof(transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 ni)(raw_base G p))as aa.
 pose proof(transitive _ _ _ _(Workspace.field _ _ _ _ _ 1 ni)(raw_base G p))as ii.
 assert(fee:derives G(Le(ArithmeticSubstitutionModelRecovery.syntax_limit(base p))(p 4))).
 { pose proof(Workspace.pay G(ArithmeticSubstitutionModelRecovery.syntax_limit(Var 0))(fun _=>base p)(base p)ltac:(vm_compute;lia)(fun _=>reflexive _ _))as k.
   rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_subst in k;eapply transitive;[exact k|exact(available _ _ 256 ltac:(lia) F)]. }
 pose(sc:=ApplicationScope.recover G false _ _ _ _ _ _ (base p) _ _ _ _ _ _ _ (raw _ _ F)(src _ _ F)row(dst _ _ F)fee d s).
 pose(num:=include_raw _ _ _ _ F ni).
 eapply write;[exact F|exact d|exact s|]. eapply Six.variable;[exact(six _ _ F)| |exact(room _ _ F)|exact num|
 exact(ArithmeticScopeViews.variable_bound _ _ _ _ _ _ (dst _ _ F)sc num)];registers.
Qed.
Lemma application G p n t u (F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le(ap t u)(base p)))
 (lt0:derives G(Le t(base p)))(rt0:derives G(Le u(base p)))(l:derives G(made p n t))(r:derives G(made p n u)):
 derives G(made p n(ap t u)).
Proof.
 select_seed l xb xc. select_seed r yb yc.
 eapply write;[exact F|exact d|exact s|]. eapply Six.application;[exact(six _ _ F)| |exact(room _ _ F)|exact xc|exact yc];registers.
Qed.
Lemma abstraction G p n A t (F:derives G(funded p))(d:derives G(Le n(base p)))(s:derives G(Le(lam A t)(base p)))
 (da:derives G(Le A(base p)))(dt:derives G(Le t(base p)))(l:derives G(made p n A))(r:derives G(made p(Succ n)t)):
 derives G(made p n(lam A t)).
Proof.
 select_seed l xb xc. select_seed r yb yc.
 eapply write;[exact F|exact d|exact s|]. eapply Six.abstraction;[exact(six _ _ F)| |exact(room _ _ F)|exact xc|exact yc];registers.
Qed.
Lemma domain G p n D E A i c t T g (F:derives G(funded p))(d:derives G(Le n(base p)))(a:derives G(Le A(base p)))
 (body:derives G(typed(p 0)(p 1)(Succ n)(TypingProgram.extend D A)(TypingProgram.extend E i)c t T g)):derives G(made p n A).
Proof.
 pose(wf:=TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ (src _ _ F)body).
 eapply(DomainRow.with_erasure _ _ _ _ _ _ _ _ _ _ _ (src _ _ F)wf);intros J f m y code;rewrite made_ren.
 pose proof(m _ F)as h;rewrite funded_ren in h.
 apply(write _ _ _ _ y h(m _ d)(m _ a));exact(include_code _ _ _ _ _ h code).
Qed.
