(** Bounded induction indexes the original body. All other arguments,
    including the three translated inputs, vary in recursive calls. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptSourceCoherence Require Import UntaggedRows SubstituteView SubstituteState.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Definition task e x k u y v t z:=Imp(input e k u x y v t z)(output e k v t z).
Definition schema (_:bool):=task(fun i=>Var(7+i))(Var 6)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5).
Lemma at_task e x b a:instance 6 schema b e x a=task e x(a 0)(a 1)(a 2)(a 3)(a 4)(a 5).
Proof. unfold instance,schema,task,input,old,output,tag,Untagged.row,code,SubstituteView.graph;
 cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];rewrite width_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[unfold input;repeat first[apply fact_bounded|apply bounded_and]|apply fact_bounded]. Qed.
Definition prior e x:=past(both 6 schema)e x.
Lemma read G e x k u y v t z (F:derives G(models e))(D:derives G(at_index(both 6 schema)e x))
 (H:derives G(input e k u x y v t z)):derives G(output e k v t z).
Proof.
 pose(a:=fun i=>nth i[k;u;y;v;t;z]Zero);pose(source:=and_left _ _ _ H).
 pose(U:=and_left _ _ _ (and_right _ _ _ H));pose(P:=and_right _ _ _ (and_right _ _ _ H));pose(T:=and_left _ _ _ P).
 pose(Y:=and_left _ _ _ (and_right _ _ _ P)).
 assert(bound:derives G(Le(width(e 1))(e 0)))by(get_field F).
 assert(oldbound:derives G(Le(e 1)(e 0)))by(eapply transitive;[apply(fits _ e),reflexive|exact bound]).
 pose proof(BoundedWalk.read G 6 schema true e x a D ltac:(intros [|[|[|[|[|[|i]]]]]] hi;
 first[exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 source) oldbound)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 source) oldbound)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 3 source) oldbound)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 U) bound)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 T) bound)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 Y) bound)|lia]))as I.
 rewrite at_task in I;exact(imp_elim _ _ _ I H).
Qed.
Lemma child G e parent x k u y v t z (F:derives G(models e))(P:derives G(prior e parent))(lt:derives G(Le(Succ x)parent))
 (O:derives G(old e k u x y))(U:derives G(tag e u v))(T:derives G(tag e x t))(Y:derives G(tag e y z))(C:derives G(code e v)):
 derives G(output e k v t z).
Proof.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ P lt)as D;rewrite prop_inst in D;eapply(read _ _ _ _ _ _ _ _ _ F D).
 apply and_intro;[exact O|apply and_intro;[exact U|apply and_intro;[exact T|apply and_intro;assumption]]].
Qed.
