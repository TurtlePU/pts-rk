(** Open three independently selected first contractions in one arithmetic
    context. The raw substitution facts and their original remainders stay
    linked to the three independently selected endpoints. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticFormulaActions ArithmeticEquality ArithmeticParallelPassViewSyntax ArithmeticDomainSyntax
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticParallelPassObservation ArithmeticTypedSourceParallelContractum ArithmeticNeutralApplicationResiduals.
Module ArithmeticResidualTriple.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Record input:=Input {observer:fs; depth:term; subject:term; argument:term; rounds:term; value:term; history:term}.
Definition move g c:=Input (ren g (observer c))(rn g (depth c))(rn g (subject c))(rn g (argument c))(rn g (rounds c))(rn g (value c))(rn g (history c)).
Definition supplied c:=ArithmeticTypedSourceParallelContractum.next (observer c)(depth c)(subject c)(argument c)(history c)(rounds c)(value c).
Definition row c y H:=ArithmeticNeutralApplicationResiduals.row (observer c)(depth c)(subject c)(argument c)(rounds c)(value c) y H.
Lemma supplied_ren c f:rename_formula f (supplied c)=supplied (move f c).
Proof. apply ArithmeticTypedSourceParallelContractum.next_rename. Qed.
Lemma row_ren c f y H:rename_formula f (row c y H)=row (move f c)(rn f y)(rn f H).
Proof. apply ArithmeticNeutralApplicationResiduals.row_ren. Qed.
Lemma twice c f g y H:row (move g (move f c)) y H=row (move (fun i=>g(f i)) c) y H.
Proof. destruct c;unfold row,move,ArithmeticNeutralApplicationResiduals.row,ren;cbn [observer depth subject argument rounds value];unfold ArithmeticParallelPassViewSyntax.contracted;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Definition select G c B (H:derives G (supplied c))
 (use:forall J f y L,ext G J f->derives J (row (move f c) y L)->derives J (rename_formula f B)):derives G B.
Proof. destruct c;eapply ArithmeticNeutralApplicationResiduals.open_row;[exact H|exact use]. Qed.
Definition pair G c d B (C:derives G (supplied c))(D:derives G (supplied d))
 (use:forall J f y H z K,ext G J f->derives J (row (move f c) y H)->derives J (row (move f d) z K)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply select;[exact C|];intros J f y H m yc;pose proof (m _ D) as d0;rewrite supplied_ren in d0.
 eapply select;[exact d0|];intros K g z L h zd;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>g(f i)) (rn g y)(rn g H) z L (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h)).
 - pose proof (h _ yc) as v;rewrite row_ren,twice in v;exact v.
 - rewrite twice in zd;exact zd.
Qed.
Theorem three G c d e B (C:derives G (supplied c))(D:derives G (supplied d))(E:derives G (supplied e))
 (use:forall J f y H z K a V,ext G J f->derives J (row (move f c) y H)->derives J (row (move f d) z K)->
 derives J (row (move f e) a V)->derives J (rename_formula f B)):derives G B.
Proof.
 eapply pair;[exact C|exact D|];intros J f y H z K m yc zd;pose proof (m _ E) as e0;rewrite supplied_ren in e0.
 eapply select;[exact e0|];intros T g a V h ae;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use _ (fun i=>g(f i)) (rn g y)(rn g H)(rn g z)(rn g K) a V (ArithmeticSourceStageSelection.compose _ _ _ _ _ m h)).
 - pose proof (h _ yc) as v;rewrite row_ren,twice in v;exact v.
 - pose proof (h _ zd) as v;rewrite row_ren,twice in v;exact v.
 - rewrite twice in ae;exact ae.
Qed.
End ArithmeticResidualTriple.
Print Assumptions ArithmeticResidualTriple.three.
