(** The returned cut, both full-term erasures and their selected signed
    comparison all live in the consumer's prescribed tables. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticEquality ArithmeticDomainSyntax ArithmeticSourceStageSelection ArithmeticModelCarrier.
From ManuscriptPricedJoin Require Result.
From ManuscriptPricedInputs Require Receive.
From ManuscriptUntaggedEquality Require Sites.
From AgreementIntegration Require AgreementRebase.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews TypingViews.
From ManuscriptSourceSix Require SignedRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sh:=shift_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation raw W R:=(model W R(Succ W)).
Local Abbreviation six V H W R:=(TypingProgram.model V R(Succ W)H).
Definition row U P X K n u B Y fee T:=And(Receive.cut U P u B T)
 (And(Le Y fee)(Result.packet X K fee n T Y)).
Definition packet U P X K n u B Y fee:=BEx fee
 (row(sh U)(sh P)(sh X)(sh K)(sh n)(sh u)(sh B)(sh Y)(sh fee)(Var 0)).
Lemma row_ren U P X K n u B Y fee T f:rename_formula f(row U P X K n u B Y fee T)=
 row(rn f U)(rn f P)(rn f X)(rn f K)(rn f n)(rn f u)(rn f B)(rn f Y)(rn f fee)(rn f T).
Proof. unfold row,Receive.cut;cbn [rename_formula];rewrite fact_rename,Result.packet_ren;reflexivity. Qed.
Lemma packet_ren U P X K n u B Y fee f:rename_formula f(packet U P X K n u B Y fee)=
 packet(rn f U)(rn f P)(rn f X)(rn f K)(rn f n)(rn f u)(rn f B)(rn f Y)(rn f fee).
Proof. unfold packet,BEx;cbn [rename_formula];rewrite row_ren,!ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma put G U P X K n u B Y fee T (bound:le G T fee)(value:derives G(row U P X K n u B Y fee T)):
 derives G(packet U P X K n u B Y fee).
Proof.
 apply(ex_intro _ _ T);unfold inst,BEx;cbn [subst_formula];rewrite ArithmeticEquality.instantiate_shift_term;apply and_intro;[exact bound|].
 unfold row,Receive.cut,Result.packet;cbn[subst_formula];rewrite fact_subst,RoundLogic.locals_sub;cbn[map subst_term replace_zero];
 rewrite !ArithmeticEquality.instantiate_shift_term;exact value.
Qed.
Lemma read G U P X K n u B Y fee Z (found:derives G(packet U P X K n u B Y fee))
 (use:forall J f,moves G J f->forall T l r ep,derives J(Receive.cut(rn f U)(rn f P)(rn f u)(rn f B)T)->
 derives J(erases(rn f X)(rn f K)(rn f n)T l)->derives J(erases(rn f X)(rn f K)(rn f n)(rn f Y)r)->
 derives J(SignedRows.row(rn f X)(rn f K)(rn f n)ep l r)->le J T(rn f fee)->le J(rn f Y)(rn f fee)->le J ep(rn f fee)->
 derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ex_elim;[exact found|];match goal with |-derives (?A::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G A);pose(d:=here C A)end.
 pose(p:=and_right _ _ _(and_right _ _ _(and_right _ _ _ d))).
 eapply(Result.take _ _ _ _ _ _ _ _ p);intros J f mv l r ep epfee lc rc eq.
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(mv _ (and_left _ _ _(and_right _ _ _ d)))as cut;unfold Receive.cut in cut;rewrite fact_rename in cut.
 pose proof(mv _ (and_left _ _ _ d))as Tfit;pose proof(mv _ (and_left _ _ _(and_right _ _ _(and_right _ _ _ d))))as Yfit.
 change(derives J(Le(rn f(Var 0))(rn f(sh fee))))in Tfit.
 change(derives J(Le(rn f(sh Y))(rn f(sh fee))))in Yfit.
 unfold sh in cut,lc,rc,eq,Tfit,Yfit,epfee;cbn [map rn]in cut;
 repeat rewrite ArithmeticEquality.rename_term_comp in cut;
 repeat rewrite ArithmeticEquality.rename_term_comp in lc;
 repeat rewrite ArithmeticEquality.rename_term_comp in rc;
 repeat rewrite ArithmeticEquality.rename_term_comp in eq;
 repeat rewrite ArithmeticEquality.rename_term_comp in Tfit;
 repeat rewrite ArithmeticEquality.rename_term_comp in Yfit;
 repeat rewrite ArithmeticEquality.rename_term_comp in epfee.
 exact(use J _ (ArithmeticSourceStageSelection.compose _ _ _ _ _ m mv) _ l r ep cut lc rc eq Tfit Yfit epfee).
Qed.
Theorem copy G W R V H U P X K n u B T Y small fee
 (old:derives G(raw W R))(src:derives G(six V H W R))(dst:derives G(raw U P))(recv:derives G(six X K U P))
 (wr:le G W U)(vr:le G V X)(cut:derives G(Receive.cut W R u B T))(tp:le G T fee)(yp:le G Y fee)(pay:le G small fee)
 (data:derives G(Result.packet V H small n T Y)):derives G(packet U P X K n u B Y fee).
Proof.
 pose(out:=ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ wr old dst cut).
 eapply(Result.take _ _ _ _ _ _ _ _ data);intros J f m l r ep paid cl cr tree;rewrite packet_ren.
 pose proof(m _ old)as raw0;pose proof(m _ dst)as raw1;rewrite model_rename in raw0,raw1.
 pose proof(m _ src)as six0;pose proof(m _ recv)as six1;rewrite model_ren in six0,six1.
 pose(write:=fun k xs=>AgreementRebase.store J _ _ _ _ _ _ _ _ k xs raw0 raw1(m _ wr)six0 six1(m _ vr)).
 pose proof(m _ out)as newcut;rewrite fact_rename in newcut.
 eapply put;[exact(m _ tp)|apply and_intro;[exact newcut|apply and_intro;[exact(m _ yp)|]]].
 eapply ManuscriptPricedJoin.Result.put;[exact(write _ _ cl)|exact(write _ _ cr)|].
 eapply Sites.put;[eapply transitive;[exact paid|exact(m _ pay)]|exact(write _ _ tree)].
Qed.
