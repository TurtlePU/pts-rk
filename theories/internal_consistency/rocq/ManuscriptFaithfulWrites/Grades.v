(** The numeric grade and the successor of its index both fit the physical
    grade telescope, irrespective of the carrier of the six-rule model. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticSuccessorDeductions ArithmeticRelativeHornActions ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
From ManuscriptArithmeticTyping Require Import TypingViews TypingProgram HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Definition bound E i g:=And(Le(Succ i)E)(Le g E).
Definition query(e:env)i E g:=Imp(HeadFacts.lookup(e 0)(e 1)E i g)(bound E i g).
Definition schema(_:bool):=query(fun j=>Var(3+j))(Var 2)(Var 0)(Var 1).
Definition model(e:env):=TypingProgram.model(e 0)(e 2)(e 3)(e 1).
Lemma small b:bounded(schema b).
Proof. unfold schema,query,bound,HeadFacts.lookup;apply bounded_imp;[apply fact_bounded|apply bounded_and;constructor]. Qed.
Lemma point b e i x:instance 2 schema b e i x=query e i(x 0)(x 1).
Proof. unfold instance,schema,query,bound,HeadFacts.lookup;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma applied e:subst_formula e(model Var)=model e.
Proof. unfold model,TypingProgram.model;rewrite ArithmeticLeastModelSubstitution.least_subst,
 ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma transfer G E i g D j h (ctx:derives G(Eq E D))(idx:derives G(Eq i j))(rank:derives G(Eq g h))
 (old:derives G(bound E i g)):derives G(bound D j h).
Proof.
 apply and_intro;eapply right_equality;[exact ctx| |exact ctx|];eapply left_equality;
 [apply ArithmeticEquality.successor;exact idx|exact(and_left _ _ _ old)|exact rank|exact(and_right _ _ _ old)].
Qed.
Lemma fit G V H E i g (row:derives G(HeadFacts.lookup V H E i g)):
 forall j,j<2->derives G(Le(nth j[E;g]Zero)V).
Proof. intros [|[|j]] ok;first[exact(Workspace.field _ _ _ _ _ 0 row)|exact(Workspace.field _ _ _ _ _ 2 row)|lia]. Qed.
Lemma advance G e i b (M:derives G(subst_formula e(model Var)))(P:derives G(past(both 2 schema)e i)):
 derives G(instance 2 schema b e i Var).
Proof.
 rewrite applied in M;rewrite point;apply imp_intro.
 eapply(TypingViews.inspect _ _ _ _ _ grades _ _ _ grade_group grade_family (under _ _ _ M)(here _ _)).
 intros op ok;destruct op;cbn in ok;try solve[exfalso;intuition discriminate].
 all:intros J f a move head child orig;change(derives J(bound (rn f(Var 0))(rn f i)(rn f(Var 1)))).
 - eapply transfer;[exact(head 0)|exact(head 1)|exact(head 2)|].
   apply and_intro.
   + eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|apply ArithmeticBinaryConstructors.second_bound].
   + apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound.
 - pose(row:=child 0 _ _ eq_refl).
   pose proof(move _ (under _ _ _ P))as prior;rewrite past_ren in prior.
   pose(lt:=right_equality _ _ _ _ (head 1)(reflexive _ _)).
   pose proof(BoundedWalk.child J 2 schema true(act f e)(rn f i)(a 2)(fun j=>nth j[a 0;a 3]Zero)
     prior lt(fit _ _ _ _ _ _ row))as use;rewrite point in use.
   pose(sz:=imp_elim _ _ _ use row).
   eapply transfer;[exact(head 0)|exact(head 1)|exact(head 2)|]. apply and_intro.
   + eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(and_left _ _ _ sz)|
       apply ArithmeticBinaryConstructors.first_bound].
   + eapply transitive;[exact(and_right _ _ _ sz)|apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound].
Qed.
Theorem from_row G V H R m E i g (six:derives G(TypingProgram.model V R m H))(r:derives G(HeadFacts.lookup V H E i g)):
 derives G(bound E i g).
Proof.
 pose(e:=fun j=>nth j[V;H;R;m]Zero).
 pose proof(BoundedWalk.all 2 schema(model Var)small advance G e ltac:(rewrite applied;exact six))as all.
 pose proof(all_elim _ _ i all)as cell;rewrite prop_inst in cell.
 pose proof(BoundedWalk.read _ 2 schema true e i(fun j=>nth j[E;g]Zero)cell(fit _ _ _ _ _ _ r))as use.
 rewrite point in use;exact(imp_elim _ _ _ use r).
Qed.
Print Assumptions from_row.
