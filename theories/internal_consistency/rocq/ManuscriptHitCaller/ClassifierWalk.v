(** The invariant names field five of the actual six-rule typing judgment.
    Every physical child returns its classifier Code in the same receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticDomainSyntax ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptProbeTelescope Require TypingInduction WeakRows.
From ManuscriptDeletionSeed Require Import SeedRows SeedConstructors.
From ManuscriptHitCaller Require ClassifierRows ClassifierProduct ClassifierApplication.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition invariant:=made(fun i=>Var(7+i))(Var 1)(Var 5).
Lemma matrix p x:ArithmeticFusedSymbolicVectorClock.value 7 invariant p x=made p(x 1)(x 5).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,invariant;rewrite made_sub;unfold made,budget,base,mapped;reflexivity. Qed.
Definition variable:=forall G p n D E i T,derives G(funded p)->derives G(Le n(base p))->derives G(Le T(base p))->
 derives G(fact(p 1)(Succ(p 0))Children[n;D;E])->derives G(fact(p 2)(Succ(p 3))Lookup[D;i;T])->derives G(made p n T).
Lemma cases (lookup:variable):TypingInduction.handles invariant (funded Var).
Proof.
 intros G p a x k member M frame row bounds fields kids orig I.
 rewrite funded_sub in frame.
 pose(local:=WeakRows.exact_input _ _ _ _ _ member row fields).
 pose(b:=fun j h=>transitive _ _ _ _ (bounds j h)(six_base G p)).
 pose(s:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 5 local)(six_base G p)).
 destruct k;cbn in member;try solve[exfalso;clear - member;intuition discriminate].
 all:rewrite matrix;eapply SeedRows.move;[exact(fields 0)|exact(fields 5)|].
 - exact(ClassifierRows.sort_zero _ _ _ frame(b 0 ltac:(cbv;lia))s).
 - exact(lookup _ _ _ _ _ _ _ frame(b 0 ltac:(cbv;lia))s(kids 0 _ _ eq_refl)(orig 1 _ _ eq_refl)).
 - eapply SeedConstructors.universe;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|exact(orig 3 _ _ eq_refl)].
 - pose proof(I 0 _ eq_refl)as body;rewrite matrix in body.
   eapply ClassifierProduct.abstraction;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|
   exact(b 5 ltac:(cbv;lia))|exact(kids 0 _ _ eq_refl)|exact body|exact(orig 0 _ _ eq_refl)|exact(orig 1 _ _ eq_refl)].
 - pose proof(I 0 _ eq_refl)as operator;rewrite matrix in operator.
   eapply ClassifierApplication.application;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|
   exact operator|exact(kids 1 _ _ eq_refl)|exact(orig 3 _ _ eq_refl)].
 - eapply SeedRows.write;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|].
   exact(include_code _ _ _ _ _ frame(kids 2 _ _ eq_refl)).
Qed.
Theorem at_receiver (lookup:variable) G V H W R U P L n D E c t T g
 (raw0:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dest:derives G(model U P(Succ U)))(recv:derives G(TypingProgram.model U P(Succ U)L))
 (space:derives G(Le(capacity(Add V W))U))(row:derives G(typed V H n D E c t T g)):
 derives G(made(fun i=>nth i[V;H;R;W;U;P;L]Zero)n T).
Proof.
 pose(p:=fun i=>nth i[V;H;R;W;U;P;L]Zero).
 assert(F:derives G(subst_formula p(funded Var)))by(rewrite funded_sub;exact(and_intro _ _ _ old(and_intro _ _ _ raw0(and_intro _ _ _ dest(and_intro _ _ _ recv space))))).
 pose(x:=fun i=>nth i[c;n;D;E;t;T;g]Zero).
 pose proof(TypingInduction.over_typing invariant (funded Var) ltac:(apply bounded_ex,fact_bounded) (cases lookup) G p x old F row)as h.
 rewrite matrix in h;exact h.
Qed.
Print Assumptions at_receiver.
