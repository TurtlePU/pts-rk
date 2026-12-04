(** Recover both endpoint scopes of any written Context or Tree row, including
    the internal transitivity midpoint, in one prescribed original receiver. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticModelCarrier ArithmeticSubstitutionScope
 ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticTermTowerBounds ArithmeticHornModelSubstitution.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptArithmeticEquations Require EquationProgram.
From ManuscriptObservationCost Require Import RowInduction Payment.
From ManuscriptSignedSubstitution Require Import Fold.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition raw W R:=model W R(Succ W).
Definition sc W R n s:=fact R(Succ W)Scope[n;s].
Definition pair W R n x y:=And(sc W R n x)(sc W R n y).
Definition template (_:bool):=pair(Var 8)(Var 9)(Var 0)(Var 2)(Var 3).
Definition frame e:=And(raw(e 2)(e 3))(And(raw(e 4)(e 5))(And(Le(e 2)(e 4))
 (And(Le(ArithmeticScopeCarrier.scope_limit(e 2))(e 4))(Le(Workspace.price(e 0))(e 4))))).
Lemma frame_sub e:subst_formula e(frame Var)=frame e.
Proof. unfold frame,raw,Workspace.price;cbn [subst_formula];rewrite !ArithmeticHornModelSubstitution.original_model_subst,
 ArithmeticScopeCarrier.scope_limit_subst,ArithmeticTermTowerBounds.iterate_subst;reflexivity. Qed.
Lemma actual e b n d x y:subst_formula(with_fields[n;d;x;y]e)(template b)=pair(e 4)(e 5)n x y.
Proof. unfold template,pair,sc;cbn[subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma move G e n t (F:derives G(frame e))(r:derives G(sc(e 2)(e 3)n t)):derives G(sc(e 4)(e 5)n t).
Proof. eapply ArithmeticModelCarrier.original_fact;[exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ F)))|
 exact(and_left _ _ _ F)|exact(and_left _ _ _(and_right _ _ _ F))|exact r]. Qed.
Lemma node G e q n a b(F:derives G(frame e))(N:derives G(Le n(e 0)))(T:derives G(Le(binary(tag q)a b)(e 0)))
 (L:derives G(sc(e 4)(e 5)n a))(R:derives G(sc(e 4)(e 5)(next q n)b)):
 derives G(sc(e 4)(e 5)n(binary(tag q)a b)).
Proof. exact(ChurchScope.node _ _ _ _ (and_left _ _ _(and_right _ _ _ F))
 (and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))))q n a b N T L R). Qed.
Lemma beta G e n a b u y(F:derives G(frame e))(N:derives G(Le n(e 0)))
 (T:derives G(Le(binary TApp(binary TLam a b)u)(e 0)))(A:derives G(sc(e 2)(e 3)n a))
 (B:derives G(sc(e 2)(e 3)(Succ n)b))(U:derives G(sc(e 2)(e 3)n u))
 (Y:derives G(fact(e 3)(Succ(e 2))Substitute[Zero;u;b;y])):
 derives G(pair(e 4)(e 5)n(binary TApp(binary TLam a b)u)y).
Proof.
 pose(arg:=move _ _ _ _ F U). apply and_intro.
 - apply(node _ _ AppNode _ _ _ F N T);[|exact arg].
   eapply(node _ _ LamNode _ _ _ F N);[eapply transitive;[apply ArithmeticCallBounds.forget_successor,first_bound|exact T]|
    exact(move _ _ _ _ F A)|exact(move _ _ _ _ F B)].
 - eapply ArithmeticSubstitutionScope.scope_substitute;
  [exact(and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ F))))|exact(and_left _ _ _ F)|
   exact(and_left _ _ _(and_right _ _ _ F))|apply zero|exact B|exact arg|exact Y].
Qed.
Ltac children_in I:=cbn[EquationProgram.child values]in I;repeat match goal with P:(_*_ )%type|-_=>destruct P end;
  unfold value in *;cbn[fst snd]in *;repeat rewrite actual in *.
Lemma branches:cases(frame Var)template.
Proof.
 intros i G e F regs K O head I;rewrite frame_sub in F.
 pose(N:=Payment.within _ _ _ _ _ 0 head);pose(L:=Payment.within _ _ _ _ _ 2 head);pose(R:=Payment.within _ _ _ _ _ 3 head).
 destruct i as [|q|q| | | |];try destruct q;unfold value,output;cbn [EquationProgram.fields snd];rewrite actual;
 children_in I; try solve[assumption|apply and_intro;first[assumption|eapply and_left; eassumption|eapply and_right; eassumption]].
 all:try solve[exact(beta _ _ _ _ _ _ _ F N L(O 0 _ _ eq_refl)(O 1 _ _ eq_refl)(O 2 _ _ eq_refl)(O 3 _ _ eq_refl))].
 all:try solve[apply and_intro;exact(move _ _ _ _ F(O 0 _ _ eq_refl))].
 all:try solve[apply and_intro;[eapply and_right;eassumption|eapply and_left;eassumption]].
 all:try solve[apply and_intro;[eapply and_left;eassumption|eapply and_right;eassumption]].

 all:apply and_intro;[first[eapply(node _ _ PiNode _ _ _ F N L)|eapply(node _ _ LamNode _ _ _ F N L)|eapply(node _ _ AppNode _ _ _ F N L)]|
 first[eapply(node _ _ PiNode _ _ _ F N R)|eapply(node _ _ LamNode _ _ _ F N R)|eapply(node _ _ AppNode _ _ _ F N R)]];
 first[exact(move _ _ _ _ F(O 0 _ _ eq_refl))|eapply and_left;eassumption|eapply and_right;eassumption].
Qed.
Theorem from_row G e b n d x y(M:derives G(globals e))(F:derives G(frame e))
 (old:derives G(fact(e 1)(Succ(e 0))(opcode_of b)[n;d;x;y])):
 derives G(pair(e 4)(e 5)n x y).
Proof. rewrite <- (actual e b n d x y);eapply Fold.run;[intro;apply bounded_and;apply fact_bounded|exact branches|reflexivity|exact M|
 rewrite frame_sub;exact F|exact old]. Qed.
Print Assumptions from_row.
