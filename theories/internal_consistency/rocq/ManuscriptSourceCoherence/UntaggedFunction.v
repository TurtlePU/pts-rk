(** The zero-rank translation is independent of the chosen finite table,
    also for nonstandard coded terms. *)
From Stdlib Require Import List Lia.
From ManuscriptArithmeticPass Require Import DegreeProgram RawViews.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptObservationCost Require Import Payment BoundedWalk.
From ManuscriptSourceCoherence Require Import Untagged UntaggedView.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticBinaryConstructors ArithmeticCallBounds
 ArithmeticPairDeductions ArithmeticDigitBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition frame (e:env):=And(table(e 1)(e 2))(And(table(e 3)(e 4))(And(Le(e 1)(e 0))(Le(e 3)(e 0)))).
Definition task (e:env)t u v:=Imp(row(e 1)(e 2)t u)(Imp(row(e 3)(e 4)t v)(Eq u v)).
Definition schema (_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma frame_sub e s:subst_formula s(frame e)=frame(fun i=>st s(e i)).
Proof. unfold frame;cbn [subst_formula];rewrite !model_sub;reflexivity. Qed.
Lemma frame_ren e f:rename_formula f(frame e)=frame(act f e).
Proof. unfold frame;cbn [rename_formula];rewrite !table_ren;reflexivity. Qed.
Lemma task_at e t b v:instance 2 schema b e t v=task e t(v 0)(v 1).
Proof. unfold instance,schema,task,row;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. unfold schema,task;repeat apply bounded_imp;first[apply fact_bounded|constructor]. Qed.
Lemma same_input G V H x y u (E:derives G(Eq x y))(P:derives G(row V H x u)):derives G(row V H y u).
Proof. eapply(ArithmeticFactTransport.transport _ _ _ _ [x;u]);[exact(E,(eq_reflexivity _ _,tt))|exact P]. Qed.
Definition read_at G e t u v (F:derives G(frame e))(D:derives G(at_index(both 2 schema)e t))
 (L:derives G(row(e 1)(e 2)t u))(R:derives G(row(e 3)(e 4)t v)):derives G(Eq u v).
Proof.
 pose(B:=and_right _ _ _ (and_right _ _ _ F)).
 assert(fit:forall i,i<2->derives G(Le(nth i[u;v]Zero)(e 0)))by
 (intros [|[|i]] h;[exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 L)(and_left _ _ _ B))|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 R)(and_right _ _ _ B))|lia]).
 pose proof(BoundedWalk.read _ 2 schema true e t (fun i=>nth i[u;v]Zero) D fit) as T;rewrite task_at in T.
 exact(imp_elim _ _ _ (imp_elim _ _ _ T L) R).
Qed.
Lemma child_at G e t x z u v (F:derives G(frame e))(I:derives G(past(both 2 schema)e t))
 (lt:derives G(Le(Succ x)t))(eq:derives G(Eq z x))
 (L:derives G(row(e 1)(e 2)x u))(R:derives G(row(e 3)(e 4)z v)):derives G(Eq u v).
Proof.
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ I lt)as D;rewrite prop_inst in D.
 exact(read_at _ _ _ _ _ F D L (same_input _ _ _ _ _ _ eq R)).
Qed.
Lemma compare G e t k a b (F:derives G(frame e))(I:derives G(past(both 2 schema)e t))
 (top:derives G(Eq(form k (a 0)(a 1))t))
 (eq:derives G(Eq(form k(b 0)(b 1))(form k(a 0)(a 1))))
 (L:kids G(e 1)(e 2)k a)(R:kids G(e 3)(e 4)k b):derives G(Eq(image k a)(image k b)).
Proof.
 destruct k;[apply symmetry,eq|apply symmetry,eq| | |].
 all:assert(first:derives G(Eq(a 2)(b 2)))by
  (refine(child_at _ _ _ _ _ _ _ F I _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq)
    (L 0 _ _ eq_refl)(R 0 _ _ eq_refl));eapply right_equality;[exact top|];
    eapply transitive with(t:=ArithmeticTreeCodes.pair_term(a 0)(a 1));
    [apply ArithmeticPairDeductions.left_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 all:assert(second:derives G(Eq(a 3)(b 3)))by
  (refine(child_at _ _ _ _ _ _ _ F I _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq)
    (L 1 _ _ eq_refl)(R 1 _ _ eq_refl));eapply right_equality;[exact top|];
    eapply transitive with(t:=ArithmeticTreeCodes.pair_term(a 0)(a 1));
    [apply ArithmeticPairDeductions.right_bound|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]).
 all:apply ArithmeticBinaryConstructors.binary_equal;first[exact first|exact second|
    apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|exact first]].
Qed.
Lemma point G e t b (F:derives G(subst_formula e(frame Var)))(I:derives G(past(both 2 schema)e t)):
 derives G(instance 2 schema b e t Var).
Proof.
 rewrite task_at;rewrite frame_sub in F;apply imp_intro,imp_intro.
 match goal with |- derives (?B::?A::G) _=>pose(L:=under _ B _ (here G A));pose(R:=here (A::G)B);
   pose(m:=under _ B _ (under _ A _ F));pose(i:=under _ B _ (under _ A _ I))end.
 eapply(open_row _ _ _ _ _ _ (and_left _ _ _ m) L);intros k J f a mvf X Y left.
 pose proof(mvf _ m)as frame1;rewrite frame_ren in frame1;pose proof(mvf _ i)as past1;rewrite past_ren in past1.
 pose proof(mvf _ R)as right;rewrite row_ren in right.
 pose(p:=same_input _ _ _ _ _ _ (symmetry _ _ _ X)right).
 eapply(at_form _ _ _ k a _ _ (and_left _ _ _ (and_right _ _ _ frame1))p);intros K g d mvg same out kids'.
 pose proof(mvg _ X)as top;cbn [rename_formula] in top;rewrite form_ren in top.
 pose proof(mvg _ Y)as y;cbn [rename_formula] in y;rewrite image_ren in y.
 pose proof(mvg _ frame1)as fr;rewrite frame_ren in fr.
 pose proof(mvg _ past1)as pr;rewrite past_ren in pr.
 exact(ArithmeticEquality.transitivity _ _ _ _ (symmetry _ _ _ y)
 (ArithmeticEquality.transitivity _ _ _ _ (compare _ (act g(act f e)) _ k (act g a)d fr pr top same
 (kids_ren _ _ _ _ _ _ _ mvg left) kids')out)).
Qed.
Theorem unique G V H U P x y z (A:derives G(table V H))(B:derives G(table U P))
 (L:derives G(row V H x y))(R:derives G(row U P x z)):derives G(Eq y z).
Proof.
 pose(e:=fun i=>nth i[Add V U;V;H;U;P]Zero).
 assert(F:derives G(frame e))by(repeat first[exact A|exact B|apply ArithmeticAdditionCancellation.extend_right|
  apply ArithmeticDigitBounds.extend_left|apply and_intro]).
 assert(M:derives G(subst_formula e(frame Var)))by(now rewrite frame_sub).
 pose proof(all_elim _ _ x (BoundedWalk.all 2 schema(frame Var)small point _ e M))as D;rewrite prop_inst in D.
 exact(read_at _ e _ _ _ F D L R).
Qed.
Print Assumptions unique.
