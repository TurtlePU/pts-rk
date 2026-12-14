(** One polynomial receiver suffices independently of the number of binders
    and of the number of nodes in the proof being replayed. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Payment.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From PTSrk.SelfConsistency Require Import ArithmeticScopeWeakening ArithmeticModelCarrier ArithmeticCallSyntax ArithmeticStructuralCallBounds ArithmeticNumeralDeductions ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition width V:=pair_term(numeral 32)(tuple_term(repeat(Succ V)4)).
Lemma room G V op xs (len:length xs<=4)(F:forall x,In x xs->derives G(Le x(Succ V))):
 derives G(Le(invoke op xs)(width V)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;destruct op;cbn;lia|apply Payment.tuple_room;assumption]. Qed.
Lemma tuple_at G B xs m (len:length xs<=m)(fields:forall j,j<length xs->derives G(Le(nth j xs Zero)B)):
 derives G(Le(tuple_term xs)(tuple_term(repeat B m))).
Proof. revert xs len fields;induction m;intros [|x xs] len F;try (cbn in len;lia);[apply reflexive|apply zero|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact(F 0 ltac:(cbn;lia))|].
 apply IHm;[cbn in len;lia|intros j lt;exact(F (S j) ltac:(cbn;lia))]. Qed.
Lemma next_fit G V H op n tail (len:length(n::tail)<=4)(D:derives G(fact H(Succ V)op(n::tail))):
 derives G(Le(invoke op(Succ n::tail))(width V)).
Proof. apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;destruct op;cbn;lia|].
 apply tuple_at;[exact len|intros [|j] lt].
 - apply ArithmeticSuccessorDeductions.successor_monotone;exact(Payment.within _ _ _ _ _ 0 D).
 - apply successor_right;exact(Payment.within _ _ _ _ _ (S j) D).
Qed.
Lemma covers G V:derives G(Le(Succ V)(width V)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]. Qed.
Definition params V H W R T S U P i:=nth i[V;H;W;R;T;S;U;P]Zero.
Definition setup (e:env):=And(TypingProgram.model(e 0)(e 3)(Succ(e 2))(e 1))
 (And(model(e 2)(e 3)(Succ(e 2)))(And(model(e 6)(e 7)(Succ(e 6)))
 (And(TypingProgram.model(e 4)(e 7)(Succ(e 6))(e 5))(And(Le(width(e 2))(e 6))(Le(width(e 0))(e 4)))))).
Lemma setup_sub e:subst_formula e(setup Var)=setup e.
Proof. unfold setup,TypingProgram.model,model;cbn [subst_formula];rewrite !ArithmeticLeastModelSubstitution.least_subst,
 !ArithmeticHornModelSubstitution.relative_operator_subst,!ArithmeticHornModelSubstitution.original_operator_subst;reflexivity. Qed.
Lemma setup_ren e f:rename_formula f(setup e)=setup(act f e).
Proof. rewrite <-(setup_sub e),ArithmeticFormulaActions.rename_subst_formula,setup_sub;reflexivity. Qed.
Ltac take h:=first[exact h|exact(and_left _ _ _ h)|let w:=constr:(and_right _ _ _ h) in take w].
Lemma promote G e op xs (M:derives G(setup e))(R:derives G(fact(e 3)(Succ(e 2))op xs)):
 derives G(fact(e 7)(Succ(e 6))op xs).
Proof. eapply ArithmeticModelCarrier.original_fact;[|take M|take M|exact R].
 eapply transitive;[apply successor_right,reflexive|eapply transitive;[apply covers|take M]]. Qed.
Lemma scope G e n t (M:derives G(setup e))(R:derives G(fact(e 3)(Succ(e 2))Scope[n;t])):
 derives G(fact(e 7)(Succ(e 6))Scope[Succ n;t]).
Proof. eapply ArithmeticScopeWeakening.scope_weaken;[take M|apply successor_right,reflexive|apply promote;[exact M|exact R]|].
 eapply transitive;[exact(next_fit G (e 2) (e 3) Scope n [t] ltac:(cbn;lia) R)|take M].
Qed.
Print Assumptions scope.
