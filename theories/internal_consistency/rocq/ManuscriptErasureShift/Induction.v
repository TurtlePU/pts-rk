(** Uniform transport through all five actual Code clauses, by bounded EA
    induction on their original input term. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCallArguments ArithmeticSuccessorDeductions.
From ManuscriptProbeDepth Require DepthView.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureShift Require Export Clause.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Lemma replay G e s x n d y k u v(F:derives G(funded(flip e)))(I:derives G(past e d))(B:regs_fit G(flip e)s x)
 (N:derives G(Eq(x 0)n))(D:derives G(Eq(full s x)d))(Y:derives G(Eq(ErasureFunctionViews.raw s x)y))
 (S:sites G((flip e)0)((flip e)3)(Succ((flip e)2))((flip e)1)s x)(K:derives G(Le k n))
 (C:derives G(erases((flip e)0)((flip e)1)n d y))(L:derives G(graph((flip e)6)((flip e)7)k d u))
 (R:derives G(graph((flip e)6)((flip e)7)k y v)):derives G(erases((flip e)10)((flip e)11)(Succ n)u v).
Proof.
 pose(kn:=right_equality _ _ _ _ (symmetry _ _ _ N)K).
 pose(l:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ D)(eq_reflexivity _ _)L).
 pose(r:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(symmetry _ _ _ Y)(eq_reflexivity _ _)R).
 eapply ArithmeticCallArguments.three_equal;[apply successor,N|apply eq_reflexivity|apply eq_reflexivity|].
 destruct s;try solve[eapply(joined _ _ _ _ _ _ _ _ F I D B kn S l r);discriminate].
 eapply(VarTransport.transport _ _ _ _ _ _ _ _ F kn);[|exact(snd S 0 _ _ eq_refl)|exact l|exact r].
 eapply ArithmeticCallArguments.three_equal;[exact(symmetry _ _ _ N)|exact(symmetry _ _ _ D)|exact(symmetry _ _ _ Y)|exact C].
Qed.
Definition frame e:=funded(flip e).
Lemma frame_sub e:subst_formula e(frame Var)=frame e.
Proof. unfold frame;rewrite funded_sub;reflexivity. Qed.
Lemma advance G e d b(F:derives G(subst_formula e(frame Var)))(I:derives G(past e d)):
 derives G(BoundedWalk.instance 5 History.schema b e d Var).
Proof.
 rewrite frame_sub in F;rewrite History.matrix;unfold History.task;apply imp_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives (?r::?l::?k::?c::G) _=>
 pose(row:=under _ r _ (under _ l _ (under _ k _ (here G c))));
 pose(kn:=under _ r _ (under _ l _ (here (c::G)k)));
 pose(lhs:=under _ r _ (here (k::c::G)l));pose(rhs:=here(l::k::c::G)r);
 pose(S0:=under _ r _ (under _ l _ (under _ k _ (under _ c _ F))));
 pose(I0:=under _ r _ (under _ l _ (under _ k _ (under _ c _ I)))) end.
 eapply(DepthView.inspect _ ((flip e)0)((flip e)3)(Succ((flip e)2))((flip e)1)DepthView.Erasure _ _ (source_six _ _ (base _ _ S0))row).
 intros i inc J f m B E C O guard.
 pose proof(m _ S0)as f1;unfold frame in f1;rewrite funded_ren in f1.
 pose proof(m _ I0)as i1;unfold past in i1;rewrite BoundedWalk.past_ren in i1.
 pose proof(m _ row)as c1;rewrite erases_ren in c1.
 pose proof(m _ lhs)as l1;pose proof(m _ rhs)as r1;rewrite graph_ren in l1,r1.
 rewrite erases_ren.
 destruct i;try solve[exfalso;cbn[DepthView.groups In]in inc;intuition discriminate].
 1:eapply(replay J(mapped(rn f)e)esort Var _ _ _ _ _ _ f1 i1 B (E 0)(E 1)(E 2)(C,O)(m _ kn)c1 l1 r1).
 1:eapply(replay J(mapped(rn f)e)evar Var _ _ _ _ _ _ f1 i1 B (E 0)(E 1)(E 2)(C,O)(m _ kn)c1 l1 r1).
 1:eapply(replay J(mapped(rn f)e)epi Var _ _ _ _ _ _ f1 i1 B (E 0)(E 1)(E 2)(C,O)(m _ kn)c1 l1 r1).
 1:eapply(replay J(mapped(rn f)e)elam Var _ _ _ _ _ _ f1 i1 B (E 0)(E 1)(E 2)(C,O)(m _ kn)c1 l1 r1).
 1:eapply(replay J(mapped(rn f)e)eapp Var _ _ _ _ _ _ f1 i1 B (E 0)(E 1)(E 2)(C,O)(m _ kn)c1 l1 r1).
Qed.
Theorem walk G a n t y k u v(F:derives G(funded a))(K:derives G(Le k n))(C:derives G(erases(a 0)(a 1)n t y))
 (L:derives G(graph(a 6)(a 7)k t u))(R:derives G(graph(a 6)(a 7)k y v)):derives G(erases(a 10)(a 11)(Succ n)u v).
Proof.
 pose proof(BoundedWalk.all 5 History.schema(frame Var)History.small advance G(flip a)ltac:(rewrite frame_sub;exact F))as all.
 pose proof(all_elim _ _ t all)as entry;rewrite BoundedWalk.prop_inst in entry.
 pose proof(BoundedWalk.read _ _ _ true _ _ _ entry(History.room _ _ _ _ _ _ _ _ F C L R))as h;rewrite History.matrix in h.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h C)K)L)R).
Qed.
Print Assumptions walk.
