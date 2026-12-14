(** Restrict a tape at its original digit width.  The remainder retains
    every earlier digit and satisfies the shorter tape's physical limit. *)
From Stdlib Require Import List.
From ManuscriptPassRounds Require Import RoundPath.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticDivisionTotality ArithmeticDigitBounds ArithmeticSourceModelWitnesses
 ArithmeticBoundedDigits ArithmeticDomainSyntax ArithmeticLambdaWorkerProfile ArithmeticNormalHistoryTraversal ArithmeticDigitTotality ArithmeticTableAppend
 ArithmeticPrefixRules ArithmeticCallBounds ArithmeticClauseRenaming ArithmeticDiscreteOrder ArithmeticAdditionOrder ArithmeticBoundedDigitSubstitution.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Local Abbreviation append:=ArithmeticTableAppend.append.
Lemma divide G T W i Z
 (use:forall J f,mv G J f->forall U q,derives J(Le(Succ U)(tape_limit(rn f W)(rn f i)))->
 derives J(Eq(rn f T)(append U(Succ(rn f W))(Succ(rn f i))q))->derives J(rename_formula f Z)):derives G Z.
Proof.
 pose(div:=ArithmeticDivisionTotality.total G T(tape_limit W i)(ArithmeticDigitBounds.positive _ _)).
 eapply ex_elim;[exact div|];eapply ex_elim;[exact(and_right _ _ _(here _ _))|].
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match goal with |-derives (?A :: ?C) _=>pose(wit:=and_right _ _ _(here C A))end.
 match goal with |-derives ?J _=>assert(mv0:mv G J(fun j=>S(S j)))by(intros F x;rewrite <-ArithmeticDomainSyntax.rename_formula_comp;apply under,renaming,under,renaming,x)end.
 apply(use _ (fun j=>S(S j)) mv0 (Var 0)(Var 1)).
 all:try rewrite <-(ArithmeticEquality.rename_term_comp T S S);try rewrite <-(ArithmeticEquality.rename_term_comp W S S);try rewrite <-(ArithmeticEquality.rename_term_comp i S S).
 - exact(and_right _ _ _ wit).
 -
 eapply ArithmeticEquality.transitivity;[exact(and_left _ _ _ wit)|apply ArithmeticAdditionOrder.commutative].

Qed.
Lemma line_low G E T W i U q p e
 (split:derives G(Eq T(append U(Succ W)(Succ i)q)))(low:derives G(Le(Succ p)i))
 (line0:derives G(line E T W p e)):derives G(line E U W p e).
Proof.
 eapply(read_line _ _ _ _ _ _ _ line0);intros J f m x y xb yb both;unfold line;rewrite locals_ren;cbn [map].
 pose proof(m _ split)as eq;cbn[rename_formula rename_term]in eq.
 change(derives J(Eq(rn f T)(append(rn f U)(Succ(rn f W))(Succ(rn f i))(rn f q))))in eq.
 eapply(put _ _ _ _ _ x y);[exact xb|exact yb|].
 apply and_intro;[eapply ArithmeticLambdaWorkerProfile.low_digit;[exact eq|apply ArithmeticCallBounds.forget_successor;exact(m _ low)|exact(and_left _ _ _ both)]|].
 apply and_intro;[eapply ArithmeticLambdaWorkerProfile.low_digit;[exact eq|exact(m _ low)|exact(and_left _ _ _(and_right _ _ _ both))]|exact(and_right _ _ _(and_right _ _ _ both))].
Qed.
Lemma rows_low G E T W i U q e (split:derives G(Eq T(append U(Succ W)(Succ i)q)))(all:derives G(rows E T W(Succ i)e)):
 derives G(rows E U W i e).
Proof.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?J _=>assert(m:mv G J S)by(intros X d;do 2 apply under;apply renaming,d);
 assert(low:derives J(Le(Succ(Var 0))(shift_term i)))by apply here end.
 pose proof(m _ all)as r;rewrite rows_ren in r.
 pose(l:=ArithmeticPrefixRules.use_row _ _ _ (Var 0)r(successor_right _ _ _ low));rewrite RoundPath.at_index in l.
 apply(line_low _ E (shift_term T)(shift_term W)(shift_term i)(shift_term U)(shift_term q)(Var 0)(mapped shift_term e));[exact(m _ split)|exact low|exact l].
Qed.
Theorem intact_at G E T W base i x y e Z
 (walk:derives G(intact E T W base(Succ i)y e))(digit:derives G(dg T(Succ W)i x))
 (use:forall J f,mv G J f->forall U,derives J(intact E U(rn f W)(rn f base)(rn f i)(rn f x)(act f e))->derives J(rename_formula f Z)):
 derives G Z.
Proof.
 eapply(divide G T W i Z);intros J f mv0 U q bound split;apply(use J f mv0 U).
 pose(r:=and_right _ _ _ walk);pose proof(mv0 _ (and_left _ _ _ r))as zero0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in zero0.
 pose proof(mv0 _ (and_left _ _ _(and_right _ _ _ r)))as lines;rewrite rows_ren in lines.
 pose proof(mv0 _ digit)as tip;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in tip.
 apply and_intro;[exact bound|];apply and_intro;[eapply ArithmeticLambdaWorkerProfile.low_digit;[exact split|apply zero|exact zero0]|].
 apply and_intro;[exact(rows_low _ _ _ _ _ _ _ _ split lines)|eapply ArithmeticLambdaWorkerProfile.low_digit;[exact split|apply reflexive|exact tip]].
Qed.
Print Assumptions intact_at.
