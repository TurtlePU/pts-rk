(** The incoming tables and the fixed destination are shared by the whole
    contextual action. Only the physical incoming witness indexes recursion. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Export BoundedWalk.
From ManuscriptCostedContext Require Export BoundedPair Quadratic.
From ManuscriptCostedContext Require PaidContext Scratch.
From ManuscriptArithmeticTransport Require TraceActions.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObserverWindow Require AcceptedWindow CostWindow.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution ArithmeticAdditionCancellation ArithmeticDigitBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Definition params S T R W V H U K X O Y J N i:=nth i [Add S (Add V U);S;T;R;W;V;H;U;K;X;O;Y;J;N] Zero.
Definition raw_width (e:env):=Succ(e 4).
Definition external (e:env):=Add (raw_width e) (Add (e 5) (e 1)).
Definition step (e:env) n c x y:=fact (e 2) (Succ (e 1)) Context [n;c;x;y].
Definition input (e:env) b a E t q d p k:=accepted (e 5) (e 6) (e 7) (e 8) b a E t q d p k.
Definition result (e:env) b a E t q p k:=BoundedPair.result (e 9) (e 10) (e 11) (e 12) b a E t q p k.
Definition syntax_model (e:env):=TypingProgram.model (e 1) (e 3) (raw_width e) (e 2).
Definition old_obs (e:env):=ObservationProgram.model (e 5) (e 3) (raw_width e) (e 6).
Definition old_cost (e:env):=CostProgram.model (e 7) (e 8).
Definition target_obs (e:env):=ObservationProgram.model (e 9) (e 3) (raw_width e) (e 10).
Definition target_cost (e:env):=CostProgram.model (e 11) (e 12).
Local Abbreviation price:=ArithmeticEnvelope.price.
Definition limits (e:env):=And (Le (e 1) (e 0)) (And (Le (e 5) (e 0)) (Le (e 7) (e 0))).
Definition ready (e:env):=PaidContext.ready (e 3) (raw_width e) (e 9) (e 10) (e 11) (e 12) (external e) (e 13).
Definition premises (e:env):=And (syntax_model e) (And (old_obs e) (And (old_cost e) (And (ready e)
 (And (Le (Scratch.observer (external e) (e 13)) (e 9)) (And (model (e 4) (e 3) (raw_width e)) (limits e)))))).
Lemma premises_sub e:subst_formula e (premises Var)=premises e.
Proof. unfold premises,limits,syntax_model,old_obs,old_cost,ready;cbn [subst_formula];rewrite PaidContext.ready_sub,ArithmeticHornModelSubstitution.original_model_subst;unfold TypingProgram.model,ObservationProgram.model,CostProgram.model;rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma premises_ren e f:rename_formula f (premises e)=premises (act f e).
Proof. rewrite <-(premises_sub e),ArithmeticFormulaActions.rename_subst_formula,premises_sub;reflexivity. Qed.
Ltac take h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in take z].
Definition incoming (reverse:bool) (x y:term):=if reverse then y else x.
Definition task e b reverse d n c x y a E q p k:=Imp (step e n c x y) (Imp (input e b a E (incoming reverse x y) q d p k)
 (Imp (Le k (e 13)) (result e b a E (incoming reverse y x) q p k))).
Definition schema reverse b:=task (fun i=>Var(10+i)) b reverse (Var 9) (Var 0) (Var 1) (Var 2) (Var 3) (Var 4) (Var 5) (Var 6) (Var 7) (Var 8).
Lemma matrix reverse b e d v:instance 9 (schema reverse) b e d v=task e b reverse d (v 0)(v 1)(v 2)(v 3)(v 4)(v 5)(v 6)(v 7)(v 8).
Proof. destruct reverse;unfold instance,schema,task,step,input,result;cbn [subst_formula];rewrite fact_subst,BoundedPair.accepted_sub,BoundedPair.result_sub;reflexivity. Qed.
Lemma small reverse b:bounded(schema reverse b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[apply bounded_and;apply fact_bounded|apply bounded_imp;[constructor|apply BoundedPair.small]]]. Qed.
Definition history e reverse d:=past (both 9 (schema reverse)) e d.
Lemma arguments G e b rev n c x y a E q d p k (bounds:derives G (limits e)) (S:derives G (step e n c x y))
 (I:derives G (input e b a E (incoming rev x y) q d p k)):
 forall i,i<9->derives G (Le (nth i [n;c;x;y;a;E;q;p;k] Zero) (e 0)).
Proof.
 pose (O:=and_left _ _ _ I). pose (W:=and_right _ _ _ I).
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]] h;try lia;cbn [nth]. all:
 eapply transitive;[apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound _ _ _ _ _ 0 S)|exact (field_bound _ _ _ _ _ 1 S)|
 exact (field_bound _ _ _ _ _ 2 S)|exact (field_bound _ _ _ _ _ 3 S)|exact (field_bound _ _ _ _ _ 0 O)|exact (field_bound _ _ _ _ _ 1 O)|exact (field_bound _ _ _ _ _ 3 O)|exact (field_bound _ _ _ _ _ 2 W)|exact (field_bound _ _ _ _ _ 3 W)]|take bounds].
Qed.
Lemma recurse G e b rev d s n c x y a E q p k (bound:derives G (limits e)) (hist:derives G (history e rev d))
 (lt:derives G (Le (Succ s) d)) (S:derives G (step e n c x y)) (I:derives G (input e b a E (incoming rev x y) q s p k)) (cap:derives G (Le k (e 13))):
 derives G (result e b a E (incoming rev y x) q p k).
Proof.
 pose (v:=fun i=>nth i [n;c;x;y;a;E;q;p;k] Zero).
 pose proof (BoundedWalk.child _ 9 (schema rev) b e d s v hist lt (arguments _ _ b rev _ _ _ _ _ _ _ _ _ _ bound S I)) as H.
 rewrite matrix in H;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H S) I) cap).
Qed.
Print Assumptions recurse.
