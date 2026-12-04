(** Two bounds at a literal tape digit. The financial index is the
    original context field, shared by every decoding of that digit. *)
From Stdlib Require Import List Lia.
From ManuscriptCutTip Require TipState.
From ManuscriptCompactPrice Require Budget.
From ManuscriptFormationGraph Require CutSpine RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Definition account W z (v:env):=And(Le(v 3)(Budget.price z(v 1)))(Le(v 4)(Budget.price W(v 1))).
Definition record (e v:env) z T i:=And(digit T(Succ(CutSpine.word e))i(CutSpine.tip v))(account(e 1)z v).
Definition template:=record(tailvars 8)Var(Var 5)(Var 6)(Var 7).
Definition state(e:env) z T i:=locals 5(e 5)template[z;T;i]e.
Lemma record_sub e v z T i f:subst_formula f(record e v z T i)=record(mapped(st f)e)(mapped(st f)v)(st f z)(st f T)(st f i).
Proof. unfold record,CutSpine.tip,CutSpine.state;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,
 RuleGraph.list_sub;reflexivity. Qed.
Lemma literal e v z T i:RoundLogic.call template(front 5 v++[z;T;i])e=record e v z T i.
Proof. unfold RoundLogic.call,template;rewrite record_sub;reflexivity. Qed.
Lemma state_sub e z T i f:subst_formula f(state e z T i)=state(mapped(st f)e)(st f z)(st f T)(st f i).
Proof. unfold state;rewrite locals_sub;reflexivity. Qed.
Lemma state_ren e z T i f:rename_formula f(state e z T i)=state(mapped(rn f)e)(rn f z)(rn f T)(rn f i).
Proof. unfold state;rewrite locals_ren;reflexivity. Qed.
Lemma small e z T i:bounded(state e z T i).
Proof. apply locals_bounded;unfold template,record,account;repeat first[apply ArithmeticBoundedDigits.digit_bounded|apply bounded_and|constructor]. Qed.
Theorem put G e v z T i(fit:derives G(Le(CutSpine.tip v)(e 5)))(d:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v)))
 (price:derives G(account(e 1)z v)):derives G(state e z T i).
Proof. eapply(RoundLogic.introduce G 5 _ template _ _ v);[intros j h;exact(transitive _ _ _ _(TipState.field_room G v j h)fit)|].
 rewrite literal;exact(and_intro _ _ _ d price). Qed.
Theorem read G e v z T i(stored:derives G(state e z T i))(d:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v))):
 derives G(account(e 1)z v).
Proof.
 eapply(RoundLogic.eliminate G 5 _ template[z;T;i]e _ stored);intros J f m w _ data;cbn[map] in data;rewrite literal in data.
 pose proof(m _ d)as actual;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in actual.
 unfold CutSpine.tip,CutSpine.state in actual;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in actual.
 pose(eq:=ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _(and_left _ _ _ data)actual).
 pose(same:=fun j h=>TipState.coordinate J w(mapped(rn f)v)j h eq).
 apply and_intro;eapply left_equality;[exact(same 3 ltac:(lia))| |exact(same 4 ltac:(lia))|];
 eapply right_equality;[apply exponential,exponential,addition_right,multiplication_right;exact(same 1 ltac:(lia))|
 exact(and_left _ _ _(and_right _ _ _ data))|apply exponential,exponential,addition_right,multiplication_right;exact(same 1 ltac:(lia))|
 exact(and_right _ _ _(and_right _ _ _ data))].
Qed.
Print Assumptions read.
