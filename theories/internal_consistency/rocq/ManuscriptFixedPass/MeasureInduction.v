(** Bounded induction at the physical full input code. Six local variables
    range over the other pass fields and the measured input node count. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticTermNodesProgram
 ArithmeticWorkerBodySortSupport ArithmeticBoundedTermNodes ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution
 ArithmeticCallSyntax ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSourceModelWitnesses.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows RawViews Workspace.
From ManuscriptFixedPass Require Export MeasureViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Definition tail (e:env) i:=e(S i).
Definition setup (e:env):=And(models(tail e))(And(Le(e 1)(e 0))(Le(e 5)(e 0))).
Lemma setup_at e:subst_formula e(setup Var)=setup e.
Proof. unfold setup,models,tail,table,old,ArithmeticTermNodesProgram.query,ArithmeticWorkerBodySortSupport.query.
 cbn [subst_formula subst_term];rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 ArithmeticHornModelSubstitution.original_model_subst,ArithmeticTermNodesProgram.model_subst,ArithmeticWorkerBodySortSupport.model_subst,
 !ArithmeticCallSyntax.invoke_subst;reflexivity. Qed.
Definition point p tag d s h x y c i:=Imp(pass(p 0)(p 1)d s h x y c)
 (Imp(initial p(choose tag s h)i)(result p(choose tag x y)i)).
Definition schema tag:=point (fun j=>Var(8+j)) tag (Var 0)(Var 6)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5).
Lemma at_fields e root v tag:BoundedWalk.instance 6 schema tag e root v=
 point(tail e)tag(v 0)root(v 1)(v 2)(v 3)(v 4)(v 5).
Proof. unfold BoundedWalk.instance,schema,point,pass,pass_args,initial,result;destruct tag;cbn [choose subst_formula];
 rewrite fact_subst,ArithmeticTermNodesProgram.fact_subst,ArithmeticBoundedTermNodes.entry_subst,!ArithmeticWorkerBodySortSupport.fact_subst;reflexivity. Qed.
Definition history:=BoundedWalk.past(BoundedWalk.both 6 schema).
Lemma history_ren e s f:rename_formula f(history e s)=history(map_env f e)(rename_term f s).
Proof. apply BoundedWalk.past_ren. Qed.
Lemma local_bounds G e d s h x y c i tag (M:derives G(setup e))
 (P:derives G(pass(e 1)(e 2)d s h x y c))(I:derives G(initial(tail e)(choose tag s h)i)):
 forall j,j<6->derives G(Le(nth j [d;h;x;y;c;i] Zero)(e 0)).
Proof.
 intros [|[|[|[|[|[|j]]]]]] limit;try lia;cbn [nth].
 all:first [solve [eapply transitive with(t:=e 1);[first [exact(field _ _ _ _ _ 0 P)|exact(field _ _ _ _ _ 2 P)|
 exact(field _ _ _ _ _ 3 P)|exact(field _ _ _ _ _ 4 P)|exact(field _ _ _ _ _ 5 P)]|part M]]|
 eapply transitive with(t:=e 5);[exact(field _ _ _ _ _ 1 (and_left _ _ _ I))|part M]].
Qed.
Lemma child G e root tag d s h x y c i (M:derives G(setup e))(H:derives G(history e root))
 (smaller:derives G(Le(Succ s)root))(P:derives G(pass(e 1)(e 2)d s h x y c))
 (I:derives G(initial(tail e)(choose tag s h)i)):derives G(result(tail e)(choose tag x y)i).
Proof.
 pose(v:=fun j=>nth j [d;h;x;y;c;i] Zero).
 pose proof(BoundedWalk.child G 6 schema tag e root s v H smaller (local_bounds _ _ _ _ _ _ _ _ _ _ M P I)) as D.
 rewrite at_fields in D;exact(imp_elim _ _ _ (imp_elim _ _ _ D P) I).
Qed.
Definition steps:=forall G e s tag d h x y c i,derives G(setup e)->derives G(history e s)->
 derives G(pass(e 1)(e 2)d s h x y c)->derives G(initial(tail e)(choose tag s h)i)->
 derives G(result(tail e)(choose tag x y)i).
Theorem fold (step:steps) G e tag d s h x y c i (M:derives G(setup e))
 (P:derives G(pass(e 1)(e 2)d s h x y c))(I:derives G(initial(tail e)(choose tag s h)i)):
 derives G(result(tail e)(choose tag x y)i).
Proof.
 assert(B:forall t,bounded(schema t)).
 { intro t;unfold schema,point;apply bounded_imp;[apply fact_bounded|apply bounded_imp];
   unfold initial,result;apply bounded_and;first[apply ArithmeticTermNodesProgram.fact_bounded|
   apply ArithmeticBoundedTermNodes.entry_bounded|apply ArithmeticWorkerBodySortSupport.fact_bounded]. }
 assert(A:forall J z root t,derives J(subst_formula z(setup Var))->derives J(history z root)->
   derives J(BoundedWalk.instance 6 schema t z root Var)).
 { intros J z root t F H;rewrite setup_at in F;rewrite at_fields;apply imp_intro,imp_intro.
   eapply step;[do 2 apply under;exact F|do 2 apply under;exact H|apply under,here|apply here]. }
 pose proof(BoundedWalk.all 6 schema (setup Var) B A G e ltac:(rewrite setup_at;exact M)) as D.
 pose proof(all_elim _ _ s D)as R;rewrite BoundedWalk.prop_inst in R.
 pose proof(BoundedWalk.read G 6 schema tag e s (fun j=>nth j [d;h;x;y;c;i] Zero) R
   (local_bounds _ _ _ _ _ _ _ _ _ _ M P I)) as Q;rewrite at_fields in Q.
 exact(imp_elim _ _ _ (imp_elim _ _ _ Q P) I).
Qed.
