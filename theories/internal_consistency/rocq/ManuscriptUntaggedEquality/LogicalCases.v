(** Reflexivity compares independent sites, symmetry swaps them and
    transitivity chooses one shared erasure of the middle term. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptUntaggedEquality Require Import Sites Family.
From ManuscriptSourceSix Require SignedFamily SignedSteps SignedRows.
From ManuscriptPassPreservation Require EquationStorage.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallArguments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition frame V H R m n:=SignedRows.regs[Zero;Zero;Zero;V;H;R;m;n].
Definition er G e n x v a (h:derives G(site e n x v a)):=and_left _ _ _ (and_right _ _ _ h).
Lemma syntax G e n x v a (h:derives G(site e n x v a)):derives G(fact(e 3)(Succ(e 2))Scope[n;a]).
Proof. exact(and_right _ _ _ (and_right _ _ _ h)). Qed.
Lemma work G e V H R m n B x v a (new:derives G(TypingProgram.model V R m H))
 (wide:derives G(Le(e 4)B))(space:derives G(Le(Workspace.price B)V))(site0:derives G(site e n x v a)):
 SignedSteps.local G(frame V H R m n)B.
Proof. exact(new,space,transitive _ _ _ _ (Payment.within _ _ _ _ _ 0(er _ _ _ _ _ _ site0))wide). Qed.
Lemma fee_ren B f:rn f(Workspace.price B)=Workspace.price(rn f B).
Proof. apply ArithmeticTermTowerBounds.iterate_rename. Qed.
Theorem reflexive G e V H n x (F:derives G(tables e))(new:derives G(TypingProgram.model V(e 3)(Succ(e 2))H))
 (fits:derives G(Le(Workspace.price(e 4))V)):derives G(family e V H(Workspace.price(e 4))n x x).
Proof.
 apply introduce;intros J f v a w b m L R;rewrite fee_ren.
 pose proof(m _ F)as M;rewrite tables_ren in M. pose proof(m _ new)as N;rewrite TypingViews.model_ren in N.
 pose proof(m _ fits)as fee;cbn [rename_formula] in fee;rewrite fee_ren in fee.
 pose(eq:=agree J (act f e) _ _ _ _ _ _ _ M L R).
 pose(l:=er _ _ _ _ _ _ L);pose(p:=SignedRows.regs[rn f n;a]).
 assert(S:Workspace.small J p (rn f(e 4)))by(intros [|[|i]];first[
 exact(Payment.within _ _ _ _ _ 0 l)|exact(Payment.within _ _ _ _ _ 2 l)|destruct i;apply zero]).
 pose(cert:=EquationStorage.store J _ _ _ _ _ EquationProgram.refl p N S fee(eq_reflexivity _ _)
  (and_intro _ _ _(syntax _ _ _ _ _ _ L)(eq_reflexivity _ _))).
 apply(put _ _ _ _ _ _ _ (unary ERefl a) (EquationStorage.field _ _ _ _ _ _ cert 1)).
 eapply ArithmeticCallArguments.four_equal;[apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact eq|exact(fst cert)].
Qed.
Theorem reverse G e V H R0 m0 n x y B (new:derives G(TypingProgram.model V R0 m0 H))
 (wide:derives G(Le(e 4)B))(fits:derives G(Le(Workspace.price B)V))(previous:derives G(family e V H B n x y)):
 derives G(family e V H(Workspace.price B)n y x).
Proof.
 apply introduce;intros J f v a w b m L R;rewrite fee_ren.
 pose proof(m _ previous)as P;rewrite family_ren in P.
 pose proof(m _ new)as N;rewrite TypingViews.model_ren in N.
 pose proof(m _ fits)as fee;cbn [rename_formula] in fee;rewrite fee_ren in fee.
 pose(ctx:=work J (act f e) _ _ _ _ _ _ _ _ _ N (m _ wide) fee L).
 exact(SignedSteps.reverse_at J _ _ b a ctx
 (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2(er _ _ _ _ _ _ R))(m _ wide))
 (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2(er _ _ _ _ _ _ L))(m _ wide))
 (specialize _ _ _ _ _ _ _ _ _ _ _ _ P R L)).
Qed.
Theorem at_middle G e V H R0 m0 n x mid y B v a h c w b
 (new:derives G(TypingProgram.model V R0 m0 H))(wide:derives G(Le(e 4)B))(fits:derives G(Le(Workspace.price B)V))
 (one:derives G(family e V H B n x mid))(two:derives G(family e V H B n mid y))
 (X:derives G(site e n x v a))(M:derives G(site e n mid h c))(Y:derives G(site e n y w b)):derives G(answer V H(Workspace.price B)n a b).
Proof.
 pose(ctx:=work G e V H R0 m0 n B _ _ _ new wide fits X).
 exact(SignedSteps.join_at G _ B a c b ctx
 (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2(er _ _ _ _ _ _ X))wide)
 (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2(er _ _ _ _ _ _ M))wide)
 (transitive _ _ _ _ (Payment.within _ _ _ _ _ 2(er _ _ _ _ _ _ Y))wide)
 (specialize _ _ _ _ _ _ _ _ _ _ _ _ one X M)(specialize _ _ _ _ _ _ _ _ _ _ _ _ two M Y)).
Qed.
Print Assumptions reflexive.
Print Assumptions reverse.
Print Assumptions at_middle.
