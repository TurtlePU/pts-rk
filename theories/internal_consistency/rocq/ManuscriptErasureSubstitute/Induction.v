(** Substitution commutes with all five physical Code clauses. The operand
    donor is independent of the bounded induction on the tagged body. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticEquality ArithmeticCallArguments ArithmeticOrderDeductions ArithmeticLogicalDeductions ArithmeticDiscreteOrder.
From ManuscriptObservationCost Require BoundedWalk.
From ManuscriptProbeDepth Require DepthView.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptErasureSubstitute Require Import Frame Geometry Children History RawWrites Donor Answer AnswerViews.
From ManuscriptErasureSubstitute Require LeafCases ApplicationCase BinderCase.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Definition guard s (a:nat->term):=match s with evar=>Le(Succ(a 2))(a 0)|_=>Eq Zero Zero end.
Section Walk.
Variables (D P:formula)(small:bounded D)(supply:Donor.provider D P).
Lemma clause G e d n k u w s a x z (env:ambient D P G e d)(arg:operand D G e n k u w)
 (dep:derives G(Eq(a 0)(Succ n)))(subject:derives G(Eq(full s a)d))(output:derives G(Eq(ErasureFunctionViews.raw s a)x))
 (site:sites G(e 1)(e 4)(Succ(e 3))(e 2)s a)(g:derives G(guard s a))
 (src:derives G(erases(e 1)(e 2)(Succ n)d x))(whole:derives G(sub(e 3)(e 4)k u d z)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w x z).
Proof.
 pose(parent:=ArithmeticCallArguments.three_equal _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)
  (ArithmeticEquality.symmetry _ _ _ subject)(ArithmeticEquality.symmetry _ _ _ output)src).
 pose(sub0:=ArithmeticCallArguments.four_equal _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)(eq_reflexivity _ _)
  (ArithmeticEquality.symmetry _ _ _ subject)(eq_reflexivity _ _)whole).
 eapply(AnswerViews.align _ _ _ _ _ _ _ _ _ _ _ _ _ (eq_reflexivity _ _)output(eq_reflexivity _ _)).
 destruct s.
 - exact(LeafCases.sort D G e n k u w(a 1)(a 2)(a 3)z (funding env)arg parent sub0
   (snd site 0 _ _ eq_refl)(snd site 1 _ _ eq_refl)).
 - exact(LeafCases.variable D G e n k u w(a 1)(a 2)z (funding env)arg parent sub0(snd site 0 _ _ eq_refl)
   (ArithmeticDiscreteOrder.reflects _ _ _ (right_equality _ _ _ _ dep g))).
 - exact(BinderCase.replay D P supply G e d n k u w true a z env arg subject dep site parent sub0).
 - exact(BinderCase.replay D P supply G e d n k u w false a z env arg subject dep site parent sub0).
 - eapply(ApplicationCase.apply_case D P G e d n k u w(a 1)(a 2)(a 3)(a 4)z env arg subject parent);
   [eapply transport_input;[exact dep|apply eq_reflexivity|exact(fst site 0 _ _ eq_refl)]|
    eapply transport_input;[exact dep|apply eq_reflexivity|exact(fst site 1 _ _ eq_refl)]|exact sub0].
Qed.
Lemma single G e d n k u w a t (E:ambient D P G e d)(arg:operand D G e n k u w)
 (src:derives G(erases(e 1)(e 2)(Succ n)d a))(sub0:derives G(sub(e 3)(e 4)k u d t)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w a t).
Proof.
 eapply(DepthView.inspect G(e 1)(e 4)(Succ(e 3))(e 2)DepthView.Erasure _ _ (get _ _ source_six(funding E))src).
 intros i inc J f mv regs eq c o test.
 pose(env:=Children.move D P G J f e d mv E);pose(old:=Children.carry D G J f e n k u w mv arg).
 pose proof(mv _ src)as row;rewrite erases_ren in row.
 pose proof(mv _ sub0)as r;rewrite sub_ren in r.
 rewrite result_ren;destruct i;try solve[exfalso;cbn[DepthView.groups In]in inc;intuition discriminate].
 1:exact(clause J(Frame.mapped(rn f)e)_ _ _ _ _ esort Var _ _ env old(eq 0)(eq 1)(eq 2)(c,o)test row r).
 1:exact(clause J(Frame.mapped(rn f)e)_ _ _ _ _ evar Var _ _ env old(eq 0)(eq 1)(eq 2)(c,o)test row r).
 1:exact(clause J(Frame.mapped(rn f)e)_ _ _ _ _ epi Var _ _ env old(eq 0)(eq 1)(eq 2)(c,o)test row r).
 1:exact(clause J(Frame.mapped(rn f)e)_ _ _ _ _ elam Var _ _ env old(eq 0)(eq 1)(eq 2)(c,o)test row r).
 1:exact(clause J(Frame.mapped(rn f)e)_ _ _ _ _ eapp Var _ _ env old(eq 0)(eq 1)(eq 2)(c,o)test row r).
Qed.
Lemma point G e d b (F:derives G(subst_formula e(And(frame Var)P)))(I:derives G(History.past D e d)):
 derives G(BoundedWalk.instance 6(History.schema D)b e d Var).
Proof.
 change(derives G(And(subst_formula e(frame Var))(subst_formula e P)))in F;rewrite frame_sub in F.
 rewrite History.matrix;unfold History.task;apply imp_intro,imp_intro,imp_intro,imp_intro.
 match goal with |-derives (?a::?k::?s::?c::?J) _=>
 pose(p:=fun A (o:derives J A)=>under _ a _ (under _ k _ (under _ s _ (under _ c _ o))));
 pose(full:=under _ a _ (under _ k _ (here(c::J)s)));pose(src:=under _ a _ (under _ k _ (under _ s _ (here J c))));
 pose(arg:=replacement D _ e(Var 0)(Var 2)(Var 3)(Var 4)(under _ a _ (here(s::c::J)k))(here(k::s::c::J)a));
 exact(single _ e d _ _ _ _ _ _ (background D P _ e d(p _ (and_left _ _ _ F))(p _ (and_right _ _ _ F))(p _ I))arg src full)
 end.
Qed.
Theorem walk G e n k u w t a z (F:derives G(frame e))(extra:derives G(subst_formula e P))
 (kn:derives G(Le k n))(arg:derives G(live D e n k u w))
 (src:derives G(erases(e 1)(e 2)(Succ n)t a))(full:derives G(sub(e 3)(e 4)k u t z)):
 derives G(result(e 10)(e 11)(e 12)(e 13)n k w a z).
Proof.
 assert(p:derives G(subst_formula e(And(frame Var)P)))by(change(derives G(And(subst_formula e(frame Var))(subst_formula e P)));rewrite frame_sub;exact(and_intro _ _ _ F extra)).
 pose proof(all_elim _ _ t(BoundedWalk.all 6(History.schema D)(And(frame Var)P)(fun b=>History.small D b small)point G e p))as entry.
 rewrite BoundedWalk.prop_inst in entry;pose(v:=fun i=>nth i[n;a;k;u;w;z]Zero).
 pose(o:=replacement D G e n k u w kn arg).
 pose proof(BoundedWalk.read _ _ _ true _ _ v entry(Children.room _ _ _ _ _ _ _ _ _ _ F o src full))as h;rewrite History.matrix in h.
 exact(History.read D G e t v h src full kn arg).
Qed.
End Walk.
Print Assumptions walk.
