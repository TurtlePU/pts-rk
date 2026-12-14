(** A caller supplies a genuine source erasure and the actual chosen shift of
    its subject. The erased shift output is bounded by its own source square. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticEquality ArithmeticFormulaActions ArithmeticCallArguments.
From ManuscriptArithmeticTyping Require Import TypingProgram ErasureFunctionViews.
From ManuscriptPassRounds Require RoundLogic.
From ManuscriptSignedShift Require Allocated.
From ManuscriptErasureShift Require Export Induction Carrier.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Definition written U P T L n k t' y:=BEx(bound y)(And(graph(sh U)(sh P)(sh k)(sh y)(Var 0))
 (erases(sh T)(sh L)(Succ(sh n))(sh t')(Var 0))).
Lemma written_ren U P T L n k t' y f:rename_formula f(written U P T L n k t' y)=
 written(rn f U)(rn f P)(rn f T)(rn f L)(rn f n)(rn f k)(rn f t')(rn f y).
Proof. unfold written,BEx,graph,ShiftFrame.raw,erases;cbn[rename_formula];rewrite !fact_rename;
 cbn[map rename_term lift_rename];rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G U P T L n k t' y v(B:derives G(Le v(bound y)))(g:derives G(graph U P k y v))(c:derives G(erases T L(Succ n)t' v)):
 derives G(written U P T L n k t' y).
Proof. apply(ex_intro _ _ v);unfold inst,graph,ShiftFrame.raw,erases;cbn[subst_formula];rewrite !fact_subst;
 cbn[map subst_term replace_zero];rewrite !instantiate_shift_term;exact(and_intro _ _ _ B(and_intro _ _ _ g c)). Qed.
Theorem original G a n k t y t'(F:derives G(funded a))(K:derives G(Le k n))(C:derives G(erases(a 0)(a 1)n t y))
 (D:derives G(graph(a 2)(a 3)k t t')):derives G(written(a 8)(a 9)(a 10)(a 11)n k t' y).
Proof.
 pose(l:=old_shift _ _ _ _ F D);eapply(ScopedShift.shifted _ a n k y _ (base _ _ F)K(erased _ _ _ _ _ F C)).
 intros J f m v r sc;rewrite written_ren;pose proof(m _ F)as f1;rewrite funded_ren in f1.
 pose proof(m _ C)as c;rewrite erases_ren in c.
 pose proof(m _ l)as l1;change(derives J(rename_formula f(graph(a 6)(a 7)k t t')))in l1;rewrite graph_ren in l1.
 exact(put _ _ _ _ _ _ _ _ _ _ (size _ _ _ _ _ _ (shift_raw _ _ (base _ _ f1))r)(to_end _ _ _ _ f1 r)
 (Induction.walk _ _ _ _ _ _ _ _ f1(m _ K)c l1 r)).
Qed.
Theorem at_receiver G V H W R z U P T L n k t y t'
 (v:derives G(Le V z))(w:derives G(Le W z))(u:derives G(Le(receiver z)U))(d:derives G(Le(receiver z)T))
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model T P(Succ U)L))
 (kn:derives G(Le k n))(code:derives G(erases V H n t y))(shift:derives G(graph W R k t t')):
 derives G(written U P T L n k t' y).
Proof.
 eapply(ManuscriptSignedShift.Allocated.scratch G(Schedule.middle(start z))(Schedule.shifts(start z)));intros J f m M X m0 x0;rewrite written_ren.
 unfold Schedule.middle,Schedule.shifts,start in m0,x0;rewrite !ArithmeticTermTowerBounds.iterate_rename in m0,x0.
 pose(a:=params(rn f V)(rn f H)(rn f W)(rn f R)(rn f z)M X(rn f U)(rn f P)(rn f T)(rn f L)).
 assert(F:derives J(funded a)).
 { apply ready;[exact(m _ v)|exact(m _ w)| | |].
   - pose proof(m _ u)as h;cbn[rename_formula]in h;unfold receiver,Schedule.receiver,Schedule.shifts,Schedule.middle,start in h;rewrite !ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   - pose proof(m _ d)as h;cbn[rename_formula]in h;unfold receiver,Schedule.receiver,Schedule.shifts,Schedule.middle,start in h;rewrite !ArithmeticTermTowerBounds.iterate_rename in h;exact h.
   - pose proof(m _ raw)as r;pose proof(m _ dst)as p;rewrite model_rename in r,p.
     pose proof(m _ old)as h;pose proof(m _ six)as l;rewrite TypingViews.model_ren in h,l.
     exact(and_intro _ _ _ h(and_intro _ _ _ r(and_intro _ _ _ m0(and_intro _ _ _ x0(and_intro _ _ _ p l))))). }
 pose proof(m _ code)as c;rewrite erases_ren in c;pose proof(m _ shift)as s;rewrite graph_ren in s.
 exact(original _ a _ _ _ _ _ F (m _ kn)c s).
Qed.
Print Assumptions original.
Print Assumptions at_receiver.
