(** Strong bounded induction on the full subject, including both physical
    children of every lambda and tagged product. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticCallArguments ArithmeticDomainSyntax
 ArithmeticAdditionOrder ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticSubstitutionComposition ArithmeticCallBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptObservationCost Require BoundedWalk Payment.
From ManuscriptProbeDepth Require DepthView DepthCalls.
From ManuscriptArithmeticDecoration Require Storage.
From ManuscriptErasureLifting Require Export Clause.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition task(e:env)t n y:=Imp(erases(e 0)(e 1)n t y)(Imp(Le(spent n t)(e 4))(answer e n t y)).
Definition schema(_:bool):=task(fun i=>Var(3+i))(Var 2)(Var 0)(Var 1).
Lemma matrix b e t a:BoundedWalk.instance 2 schema b e t a=task e t(a 0)(a 1).
Proof. unfold BoundedWalk.instance,schema,task,erases,spent;cbn [subst_formula];rewrite fact_subst,answer_sub;reflexivity. Qed.
Lemma small b:bounded(schema b).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[constructor|apply bounded_and;[apply fact_bounded|constructor]]]. Qed.
Definition past e d:=BoundedWalk.past(BoundedWalk.both 2 schema)e d.
Definition locals n y i:=nth i[n;y]Zero.
Lemma bounds G e n t y(C:derives G(erases(e 0)(e 1)n t y)):forall i,i<2->derives G(Le(locals n y i)(e 0)).
Proof. intros [|[|i]] h;first[exact(Payment.within _ _ _ _ _ 0 C)|exact(Payment.within _ _ _ _ _ 2 C)|lia]. Qed.
Lemma prior G e d(h:derives G(past e d)):smaller G e d.
Proof. intros n t y lt b c.
 pose proof(BoundedWalk.child G 2 schema true e d t(locals n y)h lt(bounds _ _ _ _ _ c))as ih;
 rewrite matrix in ih;exact(imp_elim _ _ _ (imp_elim _ _ _ ih c)b).
Qed.
Lemma descendants G e s x(B:inside G e(x 0)(full s x))(ih:smaller G e(full s x))
 (C:TypingViews.premises G(e 1)(Succ(e 0))(recursive_rows(rule s)x)):children G e s x.
Proof.
 intros j n t y h;pose(c:=C j _ _ h);destruct s;destruct j as [|[|j]];cbn[recursive_rows rule nth_error]in h;
 try(discriminate);try(destruct j;discriminate);injection h as <- <- <-.
 all:eapply ih;[first[apply DepthCalls.domain|apply DepthCalls.bin_left|apply DepthCalls.bin_right]|
 first[eapply(child _ _ true _ _ _ B)|eapply(child _ _ false _ _ _ B)];first[apply DepthCalls.domain|apply DepthCalls.bin_left|apply DepthCalls.bin_right]|exact c].
Qed.
Lemma rename_out G e n m t s y v(N:derives G(Eq n m))(T:derives G(Eq t s))(Y:derives G(Eq y v))
 (a:derives G(answer e n t y)):derives G(answer e m s v).
Proof.
 apply and_intro;[exact(ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ N T Y(and_left _ _ _ a))|].
 eapply left_equality;[apply addition_left,Y|].
 eapply Storage.grow;[eapply right_equality;[exact T|apply reflexive]|exact(and_right _ _ _ a)].
Qed.
Lemma site G e s x n t y (F:derives G(frame e))(I:derives G(past e t))(b:inside G e n t)
 (N:derives G(Eq(x 0)n))(T:derives G(Eq(full s x)t))(Y:derives G(Eq(ErasureFunctionViews.raw s x)y))
 (C:TypingViews.premises G(e 1)(Succ(e 0))(recursive_rows(rule s)x))(O:inputs G e s x)
 (guard:derives G(condition(rule s)x)):derives G(answer e n t y).
Proof.
 assert(B:inside G e(x 0)(full s x))by(exact(left_equality _ _ _ _ (symmetry _ _ _(addition _ _ _ _ _ N T))b)).
 pose(ih:=prior _ _ _ I).
 assert(ch:children G e s x).
 { apply(descendants _ _ _ _ B);[intros d a v lt;exact(ih _ _ _ (right_equality _ _ _ _ T lt))|exact C]. }
 exact(rename_out _ _ _ _ _ _ _ _ N T Y(write _ _ _ _ F B ch O guard)).
Qed.
Lemma advance G e d b(F:derives G(subst_formula e(frame Var)))(I:derives G(past e d)):
 derives G(BoundedWalk.instance 2 schema b e d Var).
Proof.
 rewrite frame_sub in F;rewrite matrix;unfold task;apply imp_intro,imp_intro.
 match goal with |-derives (?b::?c::?G) _=>pose(R:=under _ b _ (here G c));pose(B:=here(c::G)b);
 pose(M:=under _ b _ (under _ c _ F));pose(P:=under _ b _ (under _ c _ I))end.
 eapply(DepthView.inspect _ (e 0)(e 3)(Succ(e 2))(e 1)DepthView.Erasure _ _ ltac:(frame_field M)R).
 intros i inc J f mv regs out C O guard.
 pose proof(mv _ M)as M1;rewrite frame_ren in M1.
 pose proof(mv _ P)as P1;unfold past in P1;rewrite BoundedWalk.past_ren in P1.
 rewrite answer_ren.
 destruct i;try solve[exfalso;cbn[DepthView.groups In]in inc;intuition discriminate].
 all:first[eapply(site J _ esort Var _ _ _ M1 P1 (mv _ B)(out 0)(out 1)(out 2)C O guard)|
 eapply(site J _ evar Var _ _ _ M1 P1 (mv _ B)(out 0)(out 1)(out 2)C O guard)|
 eapply(site J _ epi Var _ _ _ M1 P1 (mv _ B)(out 0)(out 1)(out 2)C O guard)|
 eapply(site J _ elam Var _ _ _ M1 P1 (mv _ B)(out 0)(out 1)(out 2)C O guard)|
 eapply(site J _ eapp Var _ _ _ M1 P1 (mv _ B)(out 0)(out 1)(out 2)C O guard)].
Qed.
Theorem same G e n t y(F:derives G(frame e))(B:inside G e n t)(C:derives G(erases(e 0)(e 1)n t y)):
 derives G(answer e n t y).
Proof.
 pose proof(BoundedWalk.all 2 schema(frame Var)small advance G e ltac:(rewrite frame_sub;exact F))as all.
 pose proof(all_elim _ _ t all)as h;rewrite BoundedWalk.prop_inst in h.
 pose proof(BoundedWalk.read _ _ _ true _ _ _ h(bounds _ _ _ _ _ C))as d;rewrite matrix in d.
 exact(imp_elim _ _ _ (imp_elim _ _ _ d C)B).
Qed.
Print Assumptions same.
