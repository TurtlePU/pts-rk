(** Price the endpoints of the original Substitute relation directly.
    The fixed induction range contains the row fields and the score.
    Its size puts no restriction on the original checker. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticShiftPolynomial ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors
 ArithmeticStructuralCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticExponentLaws
 ArithmeticNaturalTotality ArithmeticHornModelSubstitution ArithmeticAdditionOrder ArithmeticNumeralDeductions.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From ManuscriptSourceCoherence Require SubstituteView.
From ObserverSubstitution Require NumeralOrder.
From ManuscriptPassCertificateCost Require Double Nested Physical.
From ManuscriptPricedCuts Require Binary.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation score:=Double.score.
Local Abbreviation le G a b:=(derives G(Le a b)).
Local Abbreviation graph:=SubstituteView.graph.
Definition fixed(e:env):=And(model(e 1)(e 2)(Succ(e 1)))(Le(e 1)(e 0)).
Definition query(e:env)x k u y d h:=Imp(graph(e 1)(e 2)k u x y)
 (Imp(Le u(Q d))(Imp(Le x(Q h))(Imp(Le(score d h)(e 0))(Le y(Q(score d h)))))).
Definition schema (_:bool):=query(fun i=>Var(6+i))(Var 5)(Var 0)(Var 1)(Var 2)(Var 3)(Var 4).
Lemma exact_at e x v b:instance 5 schema b e x v=query e x(v 0)(v 1)(v 2)(v 3)(v 4).
Proof. unfold instance,schema,query,graph;cbn [subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma fixed_ren e f:rename_formula f(fixed e)=fixed(act f e).
Proof. unfold fixed;cbn [rename_formula];rewrite model_rename;reflexivity. Qed.
Lemma fixed_sub e:subst_formula e(fixed Var)=fixed e.
Proof. unfold fixed;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst;reflexivity. Qed.
Lemma regs G e x k u y d h (F:derives G(fixed e))(sub:derives G(graph(e 1)(e 2)k u x y))(room:le G(score d h)(e 0)):
 forall i,i<5->le G(nth i[k;u;y;d;h]Zero)(e 0).
Proof.
 intros [|[|[|[|[|i]]]]] limit;try lia;
 first[exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 0 sub)(and_right _ _ _ F))|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 1 sub)(and_right _ _ _ F))|
 exact(transitive _ _ _ _ (Payment.within _ _ _ _ _ 3 sub)(and_right _ _ _ F))|
 exact(transitive _ _ _ _ (Double.operand G d h)room)|exact(transitive _ _ _ _ (Double.source G d h)room)].
Qed.
Lemma read G b e x k u y d h
 (row:derives G(instance 5 schema b e x(fun i=>nth i[k;u;y;d;h]Zero)))
 (sub:derives G(graph(e 1)(e 2)k u x y))(arg:le G u(Q d))(src:le G x(Q h))(room:le G(score d h)(e 0)):
 le G y(Q(score d h)).
Proof. rewrite exact_at in row;exact(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _(imp_elim _ _ _ row sub)arg)src)room). Qed.
Lemma child G e root x k u y d h(F:derives G(fixed e))(ih:derives G(past(both 5 schema)e root))
 (dec:le G(Succ x)root)(sub:derives G(graph(e 1)(e 2)k u x y))(arg:le G u(Q d))(src:le G x(Q h))(room:le G(score d h)(e 0)):
 le G y(Q(score d h)).
Proof. exact(read G true e x k u y d h (BoundedWalk.child _ 5 schema true e root x _ ih dec(regs _ _ _ _ _ _ _ _ F sub room))sub arg src room). Qed.

Lemma fork G e root q k u v a b x y d h(F:derives G(fixed e))(ih:derives G(past(both 5 schema)e root))
 (top:derives G(Eq(binary(tag q)a b)root))
 (edge:derives G(ArithmeticSubstitutionBinaryConstructors.link q(e 2)(Succ(e 1))u v))
 (lc:derives G(graph(e 1)(e 2)k u a x))(rc:derives G(graph(e 1)(e 2)(next q k)v b y))
 (arg:le G u(Q d))(src:le G(binary(tag q)a b)(Q h))(room:le G(score d h)(e 0)):
 le G(binary(tag q)x y)(Q(score d h)).
Proof.
 assert(raised:le G v(Q(Succ d))).
 { destruct q;first[exact(Nested.square _ _ _ _ arg(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ (and_left _ _ _ F)edge))|
   eapply left_equality;[exact edge|eapply transitive;[exact arg|apply Double.bump with(n:=1)]]]. }
 eapply(Binary.levels _ _ _ _ _ _ src);intros J f m t eq la lb.
 pose proof(m _ F)as ff;rewrite fixed_ren in ff.
 pose proof(m _ ih)as prior;rewrite past_ren in prior.
 pose proof(m _ top)as root_eq;cbn [rename_formula] in root_eq;rewrite binary_rename in root_eq.
 pose proof(m _ lc)as lo;pose proof(m _ rc)as hi;rewrite SubstituteView.graph_ren in lo,hi.
 pose(p:=Binary.two_steps J(rn f d)t).
 assert(same:derives J(Eq(score(rn f d)(rn f h))(ManuscriptArithmeticDecoration.Storage.steps 14(score(Succ(Succ(rn f d)))t)))).
 { eapply transitivity;[unfold score;apply addition_right,multiplication_right;exact eq|exact p]. }
 assert(fit:le J(score(Succ(Succ(rn f d)))t)(rn f(e 0))).
 { eapply transitive;[apply (Physical.steps_grow 14)|].
   eapply left_equality;[exact same|exact(m _ room)]. }
 pose(larg:=transitive _ _ _ _ (m _ arg)(Double.bump 2 J(rn f d))).
 pose(rarg:=transitive _ _ _ _ (m _ raised)(Double.bump 1 J(Succ(rn f d)))).
 pose(left:=child J(act f e)_ _ _ _ _ _ _ ff prior(right_equality _ _ _ _ root_eq(first_bound _ _ _ _))lo larg la fit).
 pose(right:=child J(act f e)_ _ _ _ _ _ _ ff prior(right_equality _ _ _ _ root_eq(second_bound _ _ _ _))hi rarg lb fit).
 cbn [rename_formula];rewrite binary_rename.
 eapply right_equality;[unfold Double.ceiling,score;do 2 apply exponential;apply addition_right,multiplication_right,symmetry,eq|
 exact(Binary.rebuild _ _ _ _ _ _ left right)].
Qed.
Lemma step G e x k u y d h(F:derives G(fixed e))(ih:derives G(past(both 5 schema)e x))
 (sub:derives G(graph(e 1)(e 2)k u x y))(arg:le G u(Q d))(src:le G x(Q h))(room:le G(score d h)(e 0)):
 le G y(Q(score d h)).
Proof.
 eapply(SubstituteView.inspect _ _ _ _ _ _ _ _ (and_left _ _ _ F) sub);intros i J f a m cutoff op from to parts.
 pose proof(m _ F)as ff;rewrite fixed_ren in ff.
 pose proof(m _ ih)as prior;rewrite past_ren in prior.
 assert(arg':le J(a 1)(Q(rn f d)))by(eapply left_equality;[apply symmetry;exact op|exact(m _ arg)]).
 assert(src':le J(SubstituteView.source i a)(Q(rn f h)))by(eapply left_equality;[apply symmetry;exact from|exact(m _ src)]).
 cbn [rename_formula];eapply left_equality;[exact to|].
 destruct i as [v| | |q].
 - eapply transitive;[exact src'|apply Double.mono,Double.source].
 - eapply transitive;[exact arg'|apply Double.mono,Double.operand].
 - destruct parts as [[hi lo]condition].
   eapply transitive;[|eapply transitive;[exact src'|apply Double.mono,Double.source]].
   apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
   exact(NumeralOrder.natural J _ _ _ _ _ (and_left _ _ _ ff) lo hi).
 - destruct parts as [[edge lc]rc].
   exact(fork J(act f e)(rn f x)q (a 0)(a 1)(SubstituteView.lifted q a)(a 2)(a 3)(a 4)(a 5)(rn f d)(rn f h)
     ff prior from edge lc rc arg' src' (m _ room)).
Qed.
Lemma point G e x b(F:derives G(subst_formula e(fixed Var)))(ih:derives G(past(both 5 schema)e x)):
 derives G(instance 5 schema b e x Var).
Proof.
 rewrite fixed_sub in F;rewrite exact_at;do 4 apply imp_intro;eapply step;
 [do 4 apply under;exact F|do 4 apply under;exact ih|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here].
Qed.
Theorem accepted G W R k u x y d h (raw:derives G(model W R(Succ W)))
 (sub:derives G(fact R(Succ W)Substitute[k;u;x;y]))(operand:le G u(Q d))(body:le G x(Q h)):
 le G y(Q(score d h)).
Proof.
 pose(e:=fun i=>nth i[Add W(score d h);W;R]Zero).
 assert(F:derives G(fixed e))by exact(and_intro _ _ _ raw(ArithmeticAdditionCancellation.extend_right G W(score d h))).
 assert(F':derives G(subst_formula e(fixed Var)))by(rewrite fixed_sub;exact F).
 pose(room:=ArithmeticDigitBounds.extend_left G W(score d h)).
 pose proof(all_elim _ _ x(BoundedWalk.all 5 schema(fixed Var)small point G e F'))as ih;rewrite prop_inst in ih.
 exact(read G true e x k u y d h (BoundedWalk.read _ 5 schema true e x _ ih(regs _ _ _ _ _ _ _ _ F sub room))sub operand body room).
Qed.
Print Assumptions accepted.
