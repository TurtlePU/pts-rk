(** The auxiliary translation preserves original Scope, including the
    inserted application spine of a product. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import RawViews Workspace DegreeProgram.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceCoherence Require Import UntaggedRows UntaggedView UntaggedNodes SubstituteState.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticScopeConstructors ArithmeticScopeCarrier
 ArithmeticNumericConstructors ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticCallArguments ArithmeticCallBounds ArithmeticModelCarrier ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation kind:=ArithmeticBinaryConstructors.tag.
Local Abbreviation next:=ArithmeticBinaryConstructors.next.
Local Abbreviation rank0:=(TypingProgram.sort(nc 0)). Local Abbreviation ranks:=(TypingProgram.ap rank0 rank0).
Definition task e x n y:=Imp(sc(e 1)(e 2)n x)(Imp(SubstituteState.tag e x y)(sc(e 4)(e 5)n y)).
Definition schema (_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma at_task e x b a:instance 2 schema b e x a=task e x(a 0)(a 1).
Proof. unfold instance,schema,task,sc,SubstituteState.tag,Untagged.row;cbn [subst_formula];rewrite !fact_subst;cbn [map subst_term];rewrite width_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;apply fact_bounded]. Qed.
Lemma read G e x n y (F:derives G(models e))(I:derives G(at_index(both 2 schema)e x))
 (S:derives G(sc(e 1)(e 2)n x))(T:derives G(SubstituteState.tag e x y)):derives G(sc(e 4)(e 5)n y).
Proof.
 assert(b:derives G(Le(width(e 1))(e 0)))by(get_field F).
 pose(a:=fun i=>nth i[n;y]Zero). pose proof(BoundedWalk.read _ 2 schema true e x a I ltac:(
 intros [|[|i]] hi;first[exact(transitive _ _ _ _ (fits _ e _ (Payment.within _ _ _ _ _ 0 S))b)|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 T)b)|lia]))as D.
 rewrite at_task in D;exact(imp_elim _ _ _ (imp_elim _ _ _ D S)T).
Qed.
Lemma node G e q n x y (F:derives G(models e))(N:derives G(Le n(width(e 1))))
 (T:derives G(Le(Untagged.target(mode_shape q)x y)(width(e 1))))
 (L:derives G(sc(e 4)(e 5)n x))(R:derives G(sc(e 4)(e 5)(next q n)y)):
 derives G(sc(e 4)(e 5)n(Untagged.target(mode_shape q)x y)).
Proof.
 pose(B:=width(e 1)). assert(raw:derives G(model(e 4)(e 5)(Succ(e 4))))by(get_field F).
 assert(room:derives G(Le(Workspace.price B)(e 4)))by(get_field F).
 assert(pay:forall s,derives G(Le s B)->derives G(Le(invoke Scope[n;s])(e 4))).
 { intros s H;eapply transitive;[eapply ArithmeticScopeCarrier.field_limit;[exact N|exact H]|].
   eapply transitive;[|exact room].
   pose proof(Workspace.pay G (invoke Scope[Var 0;Var 0])(fun _=>B) B ltac:(vm_compute;lia)(fun _=>reflexive _ _))as D;
   rewrite ArithmeticCallSyntax.invoke_subst in D;exact D. }
 destruct q;[|exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.LamNode _ _ _ _ _ raw L R(pay _ T))|
 exact(ArithmeticScopeConstructors.node _ ArithmeticBinaryConstructors.AppNode _ _ _ _ _ raw L R(pay _ T))].
 assert(A:derives G(Le(TypingProgram.ap ranks x)B))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.first_bound G TPi (TypingProgram.ap ranks x)y))|exact T]).
 assert(BB:derives G(Le ranks B))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.first_bound G TApp ranks x))|exact A]).
 assert(CC:derives G(Le rank0 B))by(eapply transitive;[exact(ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.first_bound G TApp rank0 rank0))|exact BB]).
 assert(num:derives G(fact(e 5)(Succ(e 4))Natural[nc 0;Zero])).
 { apply ArithmeticNumericConstructors.zero;[exact raw|eapply transitive;[|exact room];
   exact(Workspace.pay G (invoke Natural[nc 0;Zero]) (fun _=>Zero) B ltac:(vm_compute;lia)(fun _=>zero _ _))]. }
 pose(s:=ArithmeticScopeConstructors.leaf G false _ _ n (nc 0) Zero raw num (eq_reflexivity _ _)(pay _ CC)).
 pose(p:=ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ n _ _ raw s s(pay _ BB)).
 pose(d:=ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.AppNode _ _ n _ _ raw p L(pay _ A)).
 exact(ArithmeticScopeConstructors.node G ArithmeticBinaryConstructors.PiNode _ _ n _ _ raw d R(pay _ T)).
Qed.
Lemma binary G e parent q n a (F:derives G(models e))(I:derives G(past(both 2 schema)e parent))
 (key:derives G(Eq(binary(kind q)(a 0)(a 1))parent))(S:derives G(sc(e 1)(e 2)n(binary(kind q)(a 0)(a 1))))
 (P:derives G(Le(Untagged.target(mode_shape q)(a 2)(a 3))(width(e 1))))(K:kids G(width(e 1))(e 3)(mode_shape q)a):
 derives G(sc(e 4)(e 5)n(Untagged.target(mode_shape q)(a 2)(a 3))).
Proof.
 pose(C:=ArithmeticScopeViews.node_children G q _ _ n _ _ (and_left _ _ _ F) S).
 eapply node;[exact F|exact(fits _ e _ (Payment.within _ _ _ _ _ 0 S))|exact P| |].
 - pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I (right_equality _ _ _ _ key (ArithmeticBinaryConstructors.first_bound G(kind q)(a 0)(a 1))))as A.
   rewrite prop_inst in A;eapply(read _ e _ _ _ F A (and_left _ _ _ C));exact(K 0 Code [a 0;a 2] ltac:(destruct q;reflexivity)).
 - pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I (right_equality _ _ _ _ key (ArithmeticBinaryConstructors.second_bound G(kind q)(a 0)(a 1))))as A.
   rewrite prop_inst in A;eapply(read _ e _ _ _ F A (and_right _ _ _ C));exact(K 1 Code [a 1;a 3] ltac:(destruct q;reflexivity)).
Qed.
Lemma point G e x b (M:derives G(subst_formula e(models Var)))(I:derives G(past(both 2 schema)e x)):
 derives G(instance 2 schema b e x Var).
Proof.
 rewrite models_sub in M;rewrite at_task;apply imp_intro,imp_intro.
 match goal with |-derives (?A::?B::G) _=>pose(T:=here (B::G) A);pose(S:=under _ A _ (here G B));
 pose(model0:=under _ A _ (under G B _ M));pose(p:=under _ A _ (under G B _ I)) end.
 eapply(open_row _ _ _ _ _ _ ltac:(get_field model0) T);intros k J f a move X Y child.
 pose proof(move _ model0)as F;rewrite models_ren in F. pose proof(move _ S)as scope;rewrite sc_ren in scope.
 pose proof(move _ T)as t;rewrite tag_ren in t. pose proof(move _ p)as prior;rewrite past_ren in prior.
 assert(scoped:derives J(sc(act f e 1)(act f e 2)(rn f(Var 0))(form k(a 0)(a 1))))by
  (eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|apply symmetry;exact X|exact scope]).
 assert(cost:derives J(Le(image k a)(width(act f e 1))))by(eapply left_equality;[apply symmetry;exact Y|exact(Payment.within _ _ _ _ _ 1 t)]).
 rewrite sc_ren;eapply ArithmeticCheckerFacts.two_equal;[apply eq_reflexivity|exact Y|].
 unfold act in child;rewrite width_ren in child.
 destruct k.
 1,2:eapply ArithmeticModelCarrier.original_fact;[eapply transitive;[apply(fits _ (act f e)),reflexive|
  eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256)|get_field F]]|exact(and_left _ _ _ F)|get_field F|exact scoped].
 all:first[exact(binary _ (act f e) _ ArithmeticBinaryConstructors.PiNode _ _ F prior X scoped cost child)|
 exact(binary _ (act f e) _ ArithmeticBinaryConstructors.LamNode _ _ F prior X scoped cost child)|
 exact(binary _ (act f e) _ ArithmeticBinaryConstructors.AppNode _ _ F prior X scoped cost child)].
Qed.
Theorem from_rows G e n x v (F:derives G(models e))(S:derives G(sc(e 1)(e 2)n x))(T:derives G(SubstituteState.tag e x v)):
 derives G(sc(e 4)(e 5)n v).
Proof.
 assert(M:derives G(subst_formula e(models Var)))by(now rewrite models_sub).
 pose proof(all_elim _ _ x(BoundedWalk.all 2 schema(models Var)small point G e M))as D;rewrite prop_inst in D;exact(read _ e _ _ _ F D S T).
Qed.
Print Assumptions from_rows.
