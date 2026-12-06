(** Each earlier edge survives appending the next concrete state digit. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTableAppend
 ArithmeticFiniteChoiceConstruction ArithmeticDigitBounds ArithmeticInductionSyntax ArithmeticStrongInduction
 ArithmeticSourceModelWitnesses ArithmeticFormulaActions ArithmeticFiniteChoiceSyntax ArithmeticPrefixRules
 ArithmeticSuccessorDeductions ArithmeticDigitSubstitution ArithmeticCallBounds.
From ManuscriptPassRounds Require Export RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation before:=ArithmeticInductionSyntax.before.
Local Abbreviation append:=ArithmeticTableAppend.append.
Definition tailvars k i:=Var(k+i).
Definition pair_row E x y T V i e:=And(digit T(Succ V)i x)
 (And(digit T(Succ V)(Succ i)y)(call E [i;x;y] e)).
Definition pair_code E:=pair_row E (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(tailvars 5).
Lemma pair_exact E x y T V i e:call (pair_code E)[x;y;T;V;i]e=pair_row E x y T V i e.
Proof. unfold call at 1;unfold pair_code,pair_row;cbn [subst_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst,call_sub;reflexivity. Qed.
Definition line E T V i e:=locals 2 V (pair_code E)[T;V;i]e.
Lemma put G E T V i x y e (X:derives G(Le x V))(Y:derives G(Le y V))(H:derives G(pair_row E x y T V i e)):
 derives G(line E T V i e).
Proof. eapply(introduce _ _ _ _ _ _ (fields [x;y] Var));[intros [|[|j]] h;try lia;assumption|].
 change (derives G(call(pair_code E)[x;y;T;V;i]e));rewrite pair_exact;exact H. Qed.
Definition read_line G E T V i e Z (H:derives G(line E T V i e))
 (go:forall J f,ArithmeticSourceModelWitnesses.extends G J f->forall x y,derives J(Le x(rn f V))->
 derives J(Le y(rn f V))->derives J(pair_row E x y(rn f T)(rn f V)(rn f i)(mapped(rn f)e))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply (eliminate _ _ _ _ _ _ _ H);intros J f m a B P.
 change (derives J(call(pair_code E)[a 0;a 1;rn f T;rn f V;rn f i](mapped(rn f)e))) in P.
 rewrite pair_exact in P;exact(go J f m (a 0)(a 1)(B 0 ltac:(lia))(B 1 ltac:(lia)) P). Qed.
Definition shape E T V e:=line E (shift_term T)(shift_term V)(Var 0)(mapped shift_term e).
Definition rows E T V n e:=before(shape E T V e)n.
Lemma line_ext E T V i e g (H:forall j,e j=g j):line E T V i e=line E T V i g.
Proof. unfold line,locals;f_equal;apply call_ext;intro j;unfold mapped;rewrite H;reflexivity. Qed.
Lemma at_index E T V i e:inst i(shape E T V e)=line E T V i e.
Proof. unfold inst,shape,line;rewrite locals_sub;cbn [map];rewrite !instantiate_shift_term.
 apply line_ext;intro;apply instantiate_shift_term. Qed.
Lemma shape_sub E T V f e:subst_formula(lift_subst f)(shape E T V e)=shape E (st f T)(st f V)(mapped(st f)e).
Proof. unfold shape,line;rewrite locals_sub;cbn [map];rewrite !ArithmeticDigitSubstitution.lift_shift.
 apply line_ext;intro;apply ArithmeticDigitSubstitution.lift_shift. Qed.
Lemma rows_ren E T V n e f:rename_formula f(rows E T V n e)=rows E (rn f T)(rn f V)(rn f n)(mapped(rn f)e).
Proof. unfold rows;rewrite ArithmeticInductionSyntax.before_rename;f_equal;unfold shape,line.
 rewrite locals_ren;cbn [map];rewrite !ArithmeticFormulaActions.rename_shift.
 apply line_ext;intro;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma rows_sub E T V n e f:subst_formula f(rows E T V n e)=rows E (st f T)(st f V)(st f n)(mapped(st f)e).
Proof. unfold rows;rewrite ArithmeticFiniteChoiceSyntax.before_subst,shape_sub;reflexivity. Qed.
Lemma rows_small E T V n e (B:bounded E):bounded(rows E T V n e).
Proof. apply bounded_all,bounded_imp;[constructor|]. apply locals_bounded.
 unfold pair_code,pair_row;apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply call_bounded,B]]. Qed.
Lemma preserve G E T V n y e (H:derives G(rows E T V n e)):
 derives G(rows E(append T(Succ V)(Succ n)y)V n e).
Proof.
 apply all_intro,imp_intro,imp_intro.
 match goal with |-derives ?J _=>pose proof(here _ _ :derives J(Le(Succ(Var 0))(shift_term n))) as strict;
 assert(R:derives J(rows E(shift_term T)(shift_term V)(shift_term n)(mapped shift_term e))) by
 (do 2 apply under;pose proof(renaming _ _ S H) as h;rewrite rows_ren in h;exact h);
 pose proof(ArithmeticPrefixRules.use_row _ _ _ _ R strict)as row end.
 rewrite at_index in row.
 eapply(read_line _ _ _ _ _ _ _ row);intros J f m x z X Z P.
 unfold shape,line;rewrite locals_ren;cbn [map].
 apply(put _ _ _ _ _ x z);[exact X|exact Z|].
 apply and_intro;[eapply ArithmeticTableAppend.old_digit;[apply successor_right;exact(m _ strict)|exact(and_left _ _ _ P)]|].
 apply and_intro;[eapply ArithmeticTableAppend.old_digit;[apply ArithmeticSuccessorDeductions.successor_monotone;exact(m _ strict)|exact(and_left _ _ _ (and_right _ _ _ P))]|exact(and_right _ _ _ (and_right _ _ _ P))].
Qed.
Definition tape_limit V i:=Exp(Mul(Succ V)(Succ i)).
Definition intact E T V seed i x e:=And(Le(Succ T)(tape_limit V i))
 (And(digit T(Succ V)Zero seed)(And(rows E T V i e)(digit T(Succ V)i x))).
Lemma seed_tape G E V s e (S:derives G(Le s V)):
 derives G(intact E(append Zero(Succ V)Zero s)V s Zero s e).
Proof. pose(W:=ArithmeticFiniteChoiceConstruction.width _ _ _ S).
 assert(Z:derives G(Le(Succ Zero)(Exp(Mul(Succ V)Zero)))) by apply ArithmeticDigitBounds.positive.
 pose(D:=ArithmeticTableAppend.append_digit _ _ _ _ _ Z W).
 apply and_intro;[apply ArithmeticTableAppend.append_range;assumption|apply and_intro;[exact D|apply and_intro;[apply ArithmeticStrongInduction.past_zero|exact D]]].
Qed.
Lemma advance G E V T s n x y e (I:derives G(intact E T V s n x e))
 (X:derives G(Le x V))(Y:derives G(Le y V))(edge:derives G(call E[n;x;y]e)):
 derives G(intact E(append T(Succ V)(Succ n)y)V s (Succ n)y e).
Proof. pose(bound:=and_left _ _ _ I). pose(tail:=and_right _ _ _ I).
 pose(W:=ArithmeticFiniteChoiceConstruction.width _ _ _ Y).
 pose(D:=ArithmeticTableAppend.append_digit _ _ _ _ _ bound W).
 apply and_intro;[exact(ArithmeticTableAppend.append_range _ _ _ _ _ bound W)|apply and_intro].
 - apply ArithmeticTableAppend.old_digit;[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact(and_left _ _ _ tail)].
 - apply and_intro;[|exact D]. apply ArithmeticPrefixRules.advance;[apply preserve;exact(and_left _ _ _ (and_right _ _ _ tail))|].
   rewrite at_index;apply(put _ _ _ _ _ x y _ X Y);apply and_intro;[apply ArithmeticTableAppend.old_digit;[apply reflexive|exact(and_right _ _ _ (and_right _ _ _ tail))]|apply and_intro;assumption].
Qed.
