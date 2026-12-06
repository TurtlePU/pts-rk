(** Bounded induction over the actual six-rule typing proof. Every child
    writes its Code in the same model, including both children of application. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticDomainSyntax ArithmeticSourceStageSelection
 ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptProbeTelescope Require TypingInduction WeakRows.
From ManuscriptErasureLifting Require Donor.
From ManuscriptDeletionSeed Require Import SeedRows SeedProduct SeedConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition invariant:=made(fun i=>Var(7+i))(Var 1)(Var 4).
Lemma matrix p x:ArithmeticFusedSymbolicVectorClock.value 7 invariant p x=made p(x 1)(x 4).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,invariant;rewrite made_sub.
 unfold made,budget,base,RoundLogic.mapped;reflexivity. Qed.
Lemma cases:TypingInduction.handles invariant (funded Var).
Proof.
 intros G p a x k member M frame row bounds fields kids orig I.
 rewrite funded_sub in frame.
 pose(local:=WeakRows.exact_input _ _ _ _ _ member row fields).
 pose(b:=fun j h=>transitive _ _ _ _ (bounds j h)(six_base G p)).
 pose(s:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 local)(six_base G p)).
 destruct k;cbn in member;try solve[exfalso;clear - member;intuition discriminate].
 all:rewrite matrix;eapply SeedRows.move;[exact(fields 0)|exact(fields 4)|].
 - eapply universe;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|exact(orig 0 _ _ eq_refl)].
 - exact(variable _ _ _ _ _ _ _ _ _ _ frame local(orig 0 _ _ eq_refl)).
 - eapply product;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|exact(kids 1 _ _ eq_refl)|exact(kids 2 _ _ eq_refl)|
   exact(orig 0 _ _ eq_refl)|exact(orig 1 _ _ eq_refl)].
 - pose proof(I 0 _ eq_refl)as body;rewrite matrix in body.
   eapply abstraction;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|exact(b 5 ltac:(cbv;lia))|exact(b 6 ltac:(cbv;lia))| |exact body].
   eapply domain;[exact frame|exact(b 0 ltac:(cbv;lia))|exact(b 5 ltac:(cbv;lia))|exact(kids 0 _ _ eq_refl)].
 - pose proof(I 0 _ eq_refl)as left;pose proof(I 1 _ eq_refl)as right;rewrite matrix in left,right.
   eapply application;[exact frame|exact(b 0 ltac:(cbv;lia))|exact s|exact(b 7 ltac:(cbv;lia))|exact(b 8 ltac:(cbv;lia))|exact left|exact right].
 - pose proof(I 0 _ eq_refl)as child;rewrite matrix in child;exact child.
Qed.
Theorem at_receiver G V H W R U P L n D E c t T g (raw0:derives G(model W R(Succ W)))
 (old:derives G(TypingProgram.model V R(Succ W)H))(dest:derives G(model U P(Succ U)))
 (recv:derives G(TypingProgram.model U P(Succ U)L))(space:derives G(Le(capacity(Add V W))U))
 (row:derives G(typed V H n D E c t T g)):
 derives G(made(fun i=>nth i[V;H;R;W;U;P;L]Zero)n t).
Proof.
 pose(p:=fun i=>nth i[V;H;R;W;U;P;L]Zero).
 assert(F:derives G(subst_formula p(funded Var)))by(rewrite funded_sub;exact(and_intro _ _ _ old(and_intro _ _ _ raw0(and_intro _ _ _ dest(and_intro _ _ _ recv space))))).
 pose(x:=fun i=>nth i[c;n;D;E;t;T;g]Zero).
 pose proof(TypingInduction.over_typing invariant (funded Var) ltac:(apply bounded_ex,fact_bounded) cases G p x old F row)as h.
 rewrite matrix in h;exact h.
Qed.
Lemma read G p n t Z(h:derives G(made p n t))
 (use:forall J f,moves G J f->forall y,derives J(Le y(rn f(budget p)))->
 derives J(erases(rn f(p 4))(rn f(p 6))(rn f n)(rn f t)y)->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact h|];match goal with |-derives (?A::?C) _=>pose(d:=here C A);
 exact(use _ S(ArithmeticSourceModelWitnesses.under_binder G A)(Var 0)(and_left _ _ _ d)(and_right _ _ _ d))end. Qed.
(** Allocate both scratch tables internally, and expose the actual Code and
    its models to an arbitrary object-EA conclusion. *)
Theorem from_typing G V H W R n D E c t T g Z (raw0:derives G(model W R(Succ W)))
 (old:derives G(TypingProgram.model V R(Succ W)H))(row:derives G(typed V H n D E c t T g))
 (use:forall J f,moves G J f->forall P L y,
 derives J(model(rn f(capacity(Add V W)))P(Succ(rn f(capacity(Add V W))))) ->
 derives J(TypingProgram.model(rn f(capacity(Add V W)))P(Succ(rn f(capacity(Add V W))))L)->
 derives J(Le y(rn f(Workspace.price(Add V W))))->
 derives J(erases(rn f(capacity(Add V W)))L(rn f n)(rn f t)y)->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(U:=capacity(Add V W)).
 eapply(Donor.aux G U);intros J f m P L dest recv.
 pose proof(m _ raw0)as r;rewrite model_rename in r;pose proof(m _ old)as o;rewrite model_ren in o.
 pose proof(m _ row)as v;unfold typed in v;rewrite fact_rename in v.
 assert(space:derives J(Le(capacity(Add(rn f V)(rn f W)))(rn f U))).
 { unfold U,capacity,Workspace.price;rewrite !ArithmeticTermTowerBounds.iterate_rename;apply reflexive. }
 pose(h:=at_receiver _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ r o dest recv space v).
 eapply(read _ _ _ _ _ h);intros K g' mv y fee code.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(mm:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv).
 pose proof(mv _ dest)as dest1;rewrite model_rename in dest1.
 pose proof(mv _ recv)as recv1;rewrite model_ren in recv1.
 cbn[rn]in dest1,recv1;rewrite !ArithmeticEquality.rename_term_comp in dest1,recv1.
 apply(use _ _ mm (rn g' P)(rn g' L)y dest1 recv1).
 - unfold budget,base,Workspace.price in fee|-*;rewrite ArithmeticTermTowerBounds.iterate_rename in fee|-*;
   cbn[nth rn]in fee;rewrite !ArithmeticEquality.rename_term_comp in fee;exact fee.
 - cbn[nth]in code;rewrite !ArithmeticEquality.rename_term_comp in code;exact code.
Qed.
Print Assumptions at_receiver.
Print Assumptions from_typing.
