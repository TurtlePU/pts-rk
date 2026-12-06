(** Uniform transport through the original Shift table. This constructs
    the translations of both endpoints even at an arbitrary cutoff. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptArithmeticPass Require Import Workspace DegreeProgram.
From ManuscriptSourceCoherence Require Import UntaggedRows UntaggedNodes ShiftView ShiftPacket ShiftAssembly.
From PTSrk.SelfConsistency Require Import ArithmeticBinaryConstructors ArithmeticModelCarrier ArithmeticCallArguments
 ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds ArithmeticDomainSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Ltac field H:=first[exact H|exact(and_left _ _ _ H)|let r:=constr:(and_right _ _ _ H)in field r].
Definition task e x k y:=Imp(graph(e 0)(e 1)k x y)(packet e k x y).
Definition schema (_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma task_at e x b v:instance 2 schema b e x v=task e x(v 0)(v 1).
Proof. unfold instance,schema,task,graph;cbn [subst_formula];rewrite fact_subst,packet_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply ShiftPacket.small]. Qed.
Lemma retarget G e k x y k' x' y' (K:derives G(Eq k k'))(X:derives G(Eq x x'))(Y:derives G(Eq y y'))
 (D:derives G(packet e k x y)):derives G(packet e k' x' y').
Proof.
 pose proof(eq_subst G k k'(packet(act S e)(Var 0)(sh x)(sh y)))as A.
 pose proof(eq_subst G x x'(packet(act S e)(sh k')(Var 0)(sh y)))as B.
 pose proof(eq_subst G y y'(packet(act S e)(sh k')(sh x')(Var 0)))as C.
 unfold inst in A,B,C;rewrite !packet_sub in A,B,C;unfold packet,second,both_rows,act in A,B,C;
 rewrite !instantiate_shift_term in A,B,C;exact(C Y(B X(A K D))).
Qed.
Lemma sub G e x k c y (P:derives G(past(both 2 schema)e x))(lt:derives G(Le(Succ c)x))
 (S:derives G(graph(e 0)(e 1)k c y)):derives G(packet e k c y).
Proof.
 pose(a:=fun i=>nth i[k;y]Zero).
 pose proof(BoundedWalk.child G 2 schema true e x c a P lt ltac:(intros [|[|i]] hi;
  first[exact(Payment.within _ _ _ _ _ 0 S)|exact(Payment.within _ _ _ _ _ 2 S)|lia]))as I.
 rewrite task_at in I;exact(imp_elim _ _ _ I S).
Qed.
Lemma leaf G e (v:bool) k a b (F:derives G(models e))
 (P:derives G(graph(e 0)(e 1)k(unary(if v then TVar else TSort)a)(unary(if v then TVar else TSort)b))):
 derives G(packet e k(unary(if v then TVar else TSort)a)(unary(if v then TVar else TSort)b)).
Proof.
 unfold graph in P;assert(include:derives G(Le(e 0)(e 3))).
 { eapply transitive with(t:=width(e 0));[apply ArithmeticAdditionCancellation.extend_right|].
   eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 256 _ (width(e 0)))|field F]. }
 eapply(ShiftPacket.put _ _ _ _ _ (unary(if v then TVar else TSort)a)(unary(if v then TVar else TSort)b)).
 - destruct v;[eapply(leaf_exact _ _ _ index a Zero)|eapply(leaf_exact _ _ _ universe a Zero)];
   first[solve[cbn;auto]|field F|exact(Payment.within _ _ _ _ _ 1 P)].
 - destruct v;[eapply(leaf_exact _ _ _ index b Zero)|eapply(leaf_exact _ _ _ universe b Zero)];
   first[solve[cbn;auto]|field F|exact(Payment.within _ _ _ _ _ 2 P)].
 - eapply ArithmeticModelCarrier.original_fact;[exact include|field F|field F|exact P].
Qed.
Lemma point G e x b (M:derives G(subst_formula e(models Var)))(I:derives G(past(both 2 schema)e x)):
 derives G(instance 2 schema b e x Var).
Proof.
 rewrite models_sub in M;rewrite task_at;apply imp_intro.
 match goal with |-derives (?A::G) _=>pose(S:=here G A);pose(F:=under _ A _ M);pose(P:=under _ A _ I) end.
 eapply(ShiftView.inspect _ _ _ _ _ _ _ (and_left _ _ _ F) S);intros i J f a move K X Y children.
 pose proof(move _ F)as m;rewrite models_ren in m.
 pose proof(move _ P)as p;rewrite past_ren in p.
 pose proof(move _ S)as s;rewrite graph_ren in s.
 rewrite packet_ren;eapply(retarget _ _ _ _ _ _ _ _ K X Y).
 assert(d:derives J(graph(rn f(e 0))(rn f(e 1))(a 0)(source i a)(dest i a))).
 { eapply ArithmeticCallArguments.three_equal;[apply symmetry;exact K|apply symmetry;exact X|apply symmetry;exact Y|exact s]. }
 destruct i as [v changed|q];[exact(leaf _ (act f e) v _ _ _ m d)|].
 destruct children as [L R];eapply(assemble _ (act f e) q _ _ _ _ _ m);
 [exact(Payment.within _ _ _ _ _ 0 d)|exact(Payment.within _ _ _ _ _ 1 d)|exact(Payment.within _ _ _ _ _ 2 d)| |].
 - eapply sub;[exact p|eapply right_equality;[exact X|apply first_bound]|exact L].
 - eapply sub;[exact p|eapply right_equality;[exact X|apply second_bound]|exact R].
Qed.
Theorem from_shift G W R H U P k x y (M:derives G(model W R(Succ W)))(T:derives G(Untagged.table(width W)H))
 (N:derives G(model U P(Succ U)))(fits:derives G(Le(Workspace.price(width W))U))(input:derives G(graph W R k x y)):
 derives G(packet(fun i=>nth i[W;R;H;U;P]Zero)k x y).
Proof.
 pose(e:=fun i=>nth i[W;R;H;U;P]Zero).
 assert(F:derives G(subst_formula e(models Var)))by(rewrite models_sub;apply and_intro;[exact M|apply and_intro;[exact T|apply and_intro;[exact N|exact fits]]]).
 pose proof(all_elim _ _ x(BoundedWalk.all 2 schema(models Var)small point G e F))as D;rewrite prop_inst in D.
 pose(v:=fun i=>nth i[k;y]Zero).
 pose proof(BoundedWalk.read G 2 schema true e x v D ltac:(intros [|[|i]] hi;
 first[exact(Payment.within _ _ _ _ _ 0 input)|exact(Payment.within _ _ _ _ _ 2 input)|lia]))as A.
 rewrite task_at in A;exact(imp_elim _ _ _ A input).
Qed.
Print Assumptions from_shift.
