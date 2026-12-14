(** The prescribed raw and six widths may differ. The same compact
    intermediate pair serves every predecessor of the original lookup. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTermTowerBounds
 ArithmeticEquality ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDigitSubstitution ArithmeticFormulaActions.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews ErasureFunctionViews.
From ManuscriptCompactGuards Require Guards.
From ManuscriptErasureLifting Require Donor.
From ManuscriptHitLookup Require State Walk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition priced z S H n T:=BEx(it 32 z)(erases(shift_term S)(shift_term H)(shift_term n)(shift_term T)(Var 0)).
Lemma priced_ren z S H n T f:rename_formula f(priced z S H n T)=
 priced(rn f z)(rn f S)(rn f H)(rn f n)(rn f T).
Proof. unfold priced,BEx,erases;cbn [rename_formula];rewrite fact_rename;
 cbn [map rn lift_rename];rewrite !ArithmeticFormulaActions.rename_shift,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Lemma store G z S H n T y (bound:derives G(Le y(it 32 z)))(code:derives G(erases S H n T y)):
 derives G(priced z S H n T).
Proof. apply(ex_intro _ _ y);unfold priced,inst,erases;cbn[subst_formula];rewrite fact_subst;
 cbn[map subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term;exact(and_intro _ _ _ bound code). Qed.
Theorem priced_lookup G V H W R U P S K n D E i T
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model S P(Succ U)K))
 (ru:derives G(Le(it 290(Add V W))U))(rs:derives G(Le(it 290(Add V W))S))
 (wf:derives G(State.wfrow V H n D E))(h:derives G(State.lookup W R D i T)):
 derives G(priced(Add V W) S K n T).
Proof.
 pose(z:=Add V W);pose(width:=it 290 z).
 eapply(Donor.aux G width);intros J f m P0 K0 raw0 six0;rewrite priced_ren.
 pose proof(m _ raw)as a;rewrite model_rename in a.
 pose proof(m _ old)as b;rewrite TypingViews.model_ren in b.
 pose proof(m _ wf)as ctx;unfold State.wfrow in ctx;rewrite fact_rename in ctx.
 pose proof(m _ h)as look;unfold State.lookup in look;rewrite fact_rename in look.
 pose(e:=fun j=>nth j[rn f z;rn f V;rn f H;rn f W;rn f R;rn f width;P0;K0]Zero).
 assert(fr:derives J(State.frame e)).
 { unfold State.frame;cbn[e nth];apply and_intro;[exact a|apply and_intro;[exact b|]].
   apply and_intro;[exact raw0|apply and_intro;[exact six0|]].
   apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply and_intro].
   - apply ArithmeticDigitBounds.extend_left.
   - unfold width;rewrite ArithmeticTermTowerBounds.iterate_rename;apply reflexive. }
 pose(out:=Walk.run J e (rn f n)(rn f D)(rn f E)(rn f i)(rn f T)fr ctx look).
 eapply(State.read_found _ _ _ _ _ _ out);intros I g move y c;rewrite priced_ren.
 pose proof(m _ dst)as r0;rewrite model_rename in r0.
 pose proof(m _ six)as s0;rewrite TypingViews.model_ren in s0.
 pose proof(move _ r0)as r;rewrite model_rename in r.
 pose proof(move _ s0)as s;rewrite TypingViews.model_ren in s.
 pose proof(move _ raw0)as ar;rewrite model_rename in ar.
 pose proof(move _ six0)as bs;rewrite TypingViews.model_ren in bs.
 pose proof(move _ (m _ ru))as rw;cbn [rename_formula]in rw;rewrite !ArithmeticTermTowerBounds.iterate_rename in rw.
 pose proof(move _ (m _ rs))as sw;cbn [rename_formula]in sw;rewrite !ArithmeticTermTowerBounds.iterate_rename in sw.
 pose(dn:=move _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 ctx)(State.v_fit _ _ fr))).
 pose(dt:=move _ (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 look)(State.w_fit _ _ fr))).
 pose(answer:=Guards.erasure I _ _ _ _ _ _ _ _ (rn g(rn f z)) _ _ y ar bs r s rw sw dn dt c).
 apply(store _ _ _ _ _ _ y);[exact(Guards.output_bound _ _ _ _ dt(and_right _ _ _ answer))|exact(and_left _ _ _ answer)].
Qed.
Theorem from_lookup G V H W R U P S K n D E i T
 (raw:derives G(model W R(Succ W)))(old:derives G(TypingProgram.model V R(Succ W)H))
 (dst:derives G(model U P(Succ U)))(six:derives G(TypingProgram.model S P(Succ U)K))
 (ru:derives G(Le(it 290(Add V W))U))(rs:derives G(Le(it 290(Add V W))S))
 (wf:derives G(State.wfrow V H n D E))(h:derives G(State.lookup W R D i T)):
 derives G(State.found S K n T).
Proof.
 eapply ex_elim;[exact(priced_lookup _ _ _ _ _ _ _ _ _ _ _ _ _ _ raw old dst six ru rs wf h)|].
 unfold shift_formula;rewrite State.found_ren;apply(State.put _ _ _ _ _ (Var 0));eapply and_right,here.
Qed.
Print Assumptions priced_lookup.
Print Assumptions from_lookup.
