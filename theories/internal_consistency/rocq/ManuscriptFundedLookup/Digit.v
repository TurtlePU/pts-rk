(** Bounded assertions about the five decoded fields of a physical tape digit. *)
From Stdlib Require Import List Lia.
From ManuscriptCutTip Require TipState Step.
From ManuscriptFormationGraph Require CutSpine RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerRowSyntax ArithmeticTermTowerBounds ArithmeticTypedSourceApplicationRules ArithmeticFiniteComprehension.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition holds A (p v:env) i:=RoundLogic.call A [v 0;v 1;v 2;v 3;v 4;i]p.
Definition record A (p v:env) T W i:=And(digit T(Succ W)i(CutSpine.tip v))(holds A p v i).
Definition template A:=record A(tailvars 8)Var(Var 5)(Var 6)(Var 7).
Definition state A p T W i:=locals 5 W(template A)[T;W;i]p.
Lemma holds_ren A p v i f:rename_formula f(holds A p v i)=holds A(mapped(rn f)p)(mapped(rn f)v)(rn f i).
Proof. apply call_ren. Qed.
Lemma literal A p v T W i:RoundLogic.call(template A)(front 5 v++[T;W;i])p=record A p v T W i.
Proof. unfold RoundLogic.call at 1;unfold template,record,holds;cbn [subst_formula];
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,call_sub;
 unfold CutSpine.tip,CutSpine.state;rewrite RuleGraph.list_sub;reflexivity. Qed.
Lemma small A p T W i(b:bounded A):bounded(state A p T W i).
Proof. apply locals_bounded,bounded_and;[apply ArithmeticBoundedDigits.digit_bounded|apply call_bounded,b]. Qed.
Lemma state_sub A p T W i f:subst_formula f(state A p T W i)=state A(mapped(st f)p)(st f T)(st f W)(st f i).
Proof. unfold state;rewrite locals_sub;reflexivity. Qed.
Lemma state_ren A p T W i f:rename_formula f(state A p T W i)=state A(mapped(rn f)p)(rn f T)(rn f W)(rn f i).
Proof. unfold state;rewrite locals_ren;reflexivity. Qed.
Lemma put G A p T W i v (paid:derives G(Le(CutSpine.tip v)W))(line:derives G(digit T(Succ W)i(CutSpine.tip v)))
 (ok:derives G(holds A p v i)):derives G(state A p T W i).
Proof. eapply(RoundLogic.introduce G 5 _ _ _ _ v);[intros j h;exact(transitive _ _ _ _(TipState.field_room G v j h)paid)|].
 rewrite literal;apply and_intro;assumption. Qed.
Definition respects A:=forall G p v w i,derives G(Eq(CutSpine.tip v)(CutSpine.tip w))->
 derives G(holds A p v i)->derives G(holds A p w i).
Lemma read G A p T W i v (respect:respects A)(stored:derives G(state A p T W i))
 (line:derives G(digit T(Succ W)i(CutSpine.tip v))):derives G(holds A p v i).
Proof.
 eapply(RoundLogic.eliminate G 5 _ (template A)[T;W;i]p _ stored);intros J f mv w _ data;rewrite holds_ren.
 cbn [map] in data;rewrite literal in data. pose proof(mv _ line)as at_tip.
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in at_tip.
 unfold CutSpine.tip,CutSpine.state in at_tip;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in at_tip.
 eapply respect;[|exact(and_right _ _ _ data)].
 exact(ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _(and_left _ _ _ data)at_tip).
Qed.
