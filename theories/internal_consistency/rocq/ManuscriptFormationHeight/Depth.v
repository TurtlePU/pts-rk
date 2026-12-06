(** Height bounds on physical proof trees. A list inherits its parent's
    height budget. Its children may each use a different smaller budget. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Inductive step:=node|empty|cons.
Definition slot i:=match i with node=>0|empty=>1|cons=>2 end.
Definition kind i:=match i with node=>Tree|_=>Children end.
Definition code i (a:env):=match i with
 |node=>pair_term(a 0)(pair_term(a 1)(a 2))|empty=>atom GEmpty|cons=>pair_term(a 0)(a 1) end.
Definition budget i (a:env):=match i with node=>a 3|empty=>a 0|cons=>a 2 end.
Definition children i (a:env):list query:=match i with
 |node=>[(Children,[a 2;a 3])]
 |empty=>[]
 |cons=>[(Tree,[a 0;a 3]);(Children,[a 1;a 2])] end.
Definition guards i:=match i with cons=>[LessEq(Succ(Var 3))(Var 2)]|_=>[] end.
Definition rule i:=ArithmeticRelativeHornSyntax.Rule
 (make(kind i)[code i Var;budget i Var](map request(children i Var))(guards i))(length(children i Var)).
Definition program:=map rule[node;empty;cons].
Definition model V H:=ArithmeticPositiveClosureSyntax.least(operator program(shift_term V)(shift_term Zero)(shift_term Zero))H(Succ V).
Definition row V H op c h:=fact H(Succ V)op[c;h].
Definition tree V H:=row V H Tree.
Definition forest V H:=row V H Children.
Lemma build G V:derives G(BEx(ArithmeticFiniteSetActions.capacity(Succ V))(model(shift_term V)(Var 0))).
Proof.
 pose proof(ArithmeticFiniteLeastRelation.construct_least G(operator program(shift_term V)(shift_term Zero)(shift_term Zero))
  (Succ V)(operator_bounded _ _ _ _))as D;unfold ArithmeticPositiveActions.insert in D;
 rewrite ArithmeticRelativeHornActions.operator_rename in D;exact D.
Qed.
Lemma model_sub V H s:subst_formula s(model V H)=model(subst_term s V)(subst_term s H).
Proof. unfold model;rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma model_ren V H f:rename_formula f(model V H)=model(rename_term f V)(rename_term f H).
Proof. unfold model;rewrite ArithmeticPositiveClosureSyntax.least_rename,ArithmeticRelativeHornActions.operator_rename;reflexivity. Qed.
Definition test i (a:env):=match i with cons=>Le(Succ(a 3))(a 2)|_=>Eq Zero Zero end.
Lemma write G V H i a (M:derives G(model V H))(B:forall j,derives G(Le(a j)V))
 (C:CostProgram.facts G V H(children i a))(guard:derives G(test i a))
 (room:derives G(Le(invoke(kind i)[code i a;budget i a])V)):
 derives G(row V H(kind i)(code i a)(budget i a)).
Proof.
 eapply(ArithmeticRelativeHornConstruction.instance G program(rule i)(slot i)V Zero Zero H(Succ V)a);
 [destruct i;reflexivity|exact M|intros;apply B|destruct i;apply eq_reflexivity| |
 |destruct i;apply eq_reflexivity|apply ArithmeticSuccessorDeductions.successor_monotone,room].
 - destruct i;try apply eq_reflexivity. apply and_intro;[exact guard|apply eq_reflexivity].
 - pose proof(CostProgram.values _ _ _ _ C)as d;destruct i;exact d.
Qed.
Lemma height_charge G i a b (small:Workspace.small G a b):
 derives G(Le(invoke(kind i)[code i a;budget i a])(Workspace.price b)).
Proof.
 destruct i;match goal with |-derives _ (Le(invoke(kind ?k)_)_) =>
   change(derives G(Le(subst_term a(invoke(kind k)[code k Var;budget k Var]))(Workspace.price b)))
 end;apply Workspace.pay;[vm_compute;lia|exact small|vm_compute;lia|exact small|vm_compute;lia|exact small].
Qed.
Theorem install G V H i a b (M:derives G(model V H))(small:Workspace.small G a b)
 (room:derives G(Le(Workspace.price b)V))(C:CostProgram.facts G V H(children i a))
 (guard:derives G(test i a)):derives G(row V H(kind i)(code i a)(budget i a)).
Proof.
 eapply(write _ _ _ _ _ M);[|exact C|exact guard|exact(transitive _ _ _ _ (height_charge G i a b small)room)].
 intro j;exact(transitive _ _ _ _ (small j)(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)room)).
Qed.
Print Assumptions build.
Print Assumptions install.
