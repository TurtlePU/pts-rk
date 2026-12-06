(** Keep the coarse installation budget and the sharp key bound on the same
    existential witness. Only the latter is passed to the enclosing price. *)
From ManuscriptSourceSix Require Import BinderSigned.
From AgreementIntegration Require Import AgreementApplicationResult AgreementApplicationBudget AgreementSelectorStep.
From AgreementIntegration Require AgreementApplication.
From ManuscriptArithmeticTyping Require TypingViews.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptPricedLift Require Profile.
From PTSrk.SelfConsistency Require Import ArithmeticParallelPassObservation ArithmeticFusedSymbolicVectorClock
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticBinaryConstructors ArithmeticContextInsertionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term. Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Inductive shape:=body|left|right.
Definition plug k side t:=match k with body=>binary TLam side t|left=>binary TApp t side|right=>binary TApp side t end.
Definition step k side e:=match k with body=>binary SLamRight side e|left=>binary SAppLeft e side|right=>binary SAppRight side e end.
Definition level k (p:nat->term)n:=match k with body=>p 8|_=>n end.
Definition guard k (p:nat->term)n:=match k with body=>Eq n(Succ(p 8))|_=>scope(p 2)(p 6)n(p 7)end.
Definition bank (p:nat->term):=And(BinderRows.receiver_bank p)(Le(p 7)(Double.ceiling(p 9))).
Definition result d m b V H n e s t:=BEx(capacity b e)
 (And(funded(sh b)(sh e)(Var 0))(And(Profile.cost(sh d)(sh m)(sh e)(Var 0))
 (row(sh V)(sh H)(sh n)(Var 0)(sh s)(sh t)))).
Definition put G d m b V H n e w s t (F:derives G(funded b e w))(C:derives G(Profile.cost d m e w))
 (R:derives G(row V H n w s t)):derives G(result d m b V H n e s t).
Proof. apply(ex_intro _ _ w);unfold inst;cbn [subst_formula subst_term replace_zero];
 rewrite funded_sub,Profile.cost_sub,row_sub;cbn [subst_term replace_zero];rewrite !ArithmeticEquality.instantiate_shift_term.
 apply and_intro;[exact(bound _ _ _ _ F)|apply and_intro;[exact F|apply and_intro;assumption]]. Qed.
Definition take G d m b V H n e s t Z (P:derives G(result d m b V H n e s t))
 (go:forall J f w,TypingViews.moves G J f->derives J(funded(rn f b)(rn f e)w)->
 derives J(Profile.cost(rn f d)(rn f m)(rn f e)w)->derives J(row(rn f V)(rn f H)(rn f n)w(rn f s)(rn f t))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply ex_elim;[exact P|]. apply(go _ S(Var 0));[intros A D;apply under,renaming,D|
 eapply and_left;eapply and_right;apply here|eapply and_left;do 2 eapply and_right;apply here|do 3 eapply and_right;apply here]. Qed.
Definition output k (p:nat->term) n e s t:=result(p 9)(p 10)(AgreementApplicationResult.base p)(p 4)(p 5)
 (level k p n)e(plug k(p 7)s)(plug k(p 7)t).
Definition point k p n e s t:=Imp(row(p 0)(p 1)n e s t)(Imp(guard k p n)(output k p n e s t)).
Definition invariant k:=point k(fun i=>Var(4+i))(Var 1)(Var 0)(Var 2)(Var 3).
Lemma plug_ren k side t f:rn f(plug k side t)=plug k(rn f side)(rn f t).
Proof. destruct k;apply ArithmeticBinaryConstructors.binary_rename. Qed.
Lemma plug_sub k side t f:subst_term f(plug k side t)=plug k(subst_term f side)(subst_term f t).
Proof. destruct k;apply ArithmeticContextInsertionSyntax.binary_subst. Qed.
Lemma result_sub d m b V H n e s t f:subst_formula f(result d m b V H n e s t)=result
 (subst_term f d)(subst_term f m)(subst_term f b)(subst_term f V)(subst_term f H)(subst_term f n)(subst_term f e)(subst_term f s)(subst_term f t).
Proof. unfold result,BEx;cbn [subst_formula];rewrite funded_sub,Profile.cost_sub,row_sub,!ArithmeticDigitSubstitution.lift_shift,capacity_sub;reflexivity. Qed.
Lemma result_ren d m b V H n e s t f:rename_formula f(result d m b V H n e s t)=result
 (rn f d)(rn f m)(rn f b)(rn f V)(rn f H)(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold result,BEx;cbn [rename_formula];rewrite fund_ren,Profile.cost_ren,row_ren,!ArithmeticFormulaActions.rename_shift,cap_ren;reflexivity. Qed.
Lemma value k p x:ArithmeticFusedSymbolicVectorClock.value 4(invariant k)p x=point k p(x 1)(x 0)(x 2)(x 3).
Proof. unfold ArithmeticFusedSymbolicVectorClock.value,invariant,point,output,AgreementApplicationResult.base,seed;
 cbn [subst_formula];rewrite row_sub,result_sub,priced_sub,!plug_sub;destruct k;unfold guard;try unfold scope;cbn [subst_formula];try rewrite fact_subst;reflexivity. Qed.
Lemma small k:bounded(invariant k).
Proof. apply bounded_imp;[apply fact_bounded|apply bounded_imp;[destruct k;[constructor|apply fact_bounded|apply fact_bounded]|]].
 apply bounded_ex,bounded_and;[constructor|apply bounded_and;[apply bounded_all,bounded_imp;constructor|apply fact_bounded]]. Qed.
Lemma output_ren k p n e s t f:rename_formula f(output k p n e s t)=output k(act f p)(rn f n)(rn f e)(rn f s)(rn f t).
Proof. unfold output;rewrite result_ren,AgreementApplication.base_ren,!plug_ren;destruct k;reflexivity. Qed.
Lemma guard_ren k p n f:rename_formula f(guard k p n)=guard k(act f p)(rn f n).
Proof. destruct k;unfold guard,scope;try rewrite fact_rename;reflexivity. Qed.
Lemma bank_sub p:subst_formula p(bank Var)=bank p.
Proof. unfold bank;cbn [subst_formula];rewrite BinderSigned.bank_value;reflexivity. Qed.
Lemma bank_ren p f:rename_formula f(bank p)=bank(act f p).
Proof. unfold bank;cbn [rename_formula];rewrite BinderSigned.bank_ren;reflexivity. Qed.
Lemma opening G k p n e s t Z (P:derives G(output k p n e s t))
 (go:forall J f w,TypingViews.moves G J f->derives J(funded(AgreementApplicationResult.base(act f p))(rn f e)w)->
 derives J(Profile.cost(act f p 9)(act f p 10)(rn f e)w)->
 derives J(row(act f p 4)(act f p 5)(level k(act f p)(rn f n))w(plug k(act f p 7)(rn f s))(plug k(act f p 7)(rn f t)))->
 derives J(rename_formula f Z)):derives G Z.
Proof. eapply take;[exact P|]. intros J f w mv F C R;apply(go J f w mv);[rewrite <-AgreementApplication.base_ren;exact F|exact C|].
 rewrite !plug_ren in R;destruct k;exact R. Qed.
