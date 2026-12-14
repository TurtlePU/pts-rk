(** Each entry names a digit of the caller's tape, a destination depth code
    and its decoded value, and the scoped replacement in a fixed receiver. *)
From Stdlib Require Import List Lia Arith.PeanoNat.
From ManuscriptCutTip Require Scoped.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutSpine CutAppBase RuleGraph.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticTowerRowSyntax ArithmeticNaturalFunctionality
 ArithmeticCallBounds ArithmeticClauseRenaming ArithmeticTypedSourceApplicationRules ArithmeticPairDeductions.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition record (e v:env) R T i:=And(digit T(Succ(CutSpine.word e))i(CutSpine.tip v))
 (And(fact(e 6)(Succ(e 5))Natural[v 2;v 5])(Scoped.account(e 1)R i(v 5)(v 4))).
Definition template:=record(tailvars 9)Var(Var 6)(Var 7)(Var 8).
Definition state(e:env) R T i:=locals 6(e 5)template[R;T;i]e.
Lemma record_sub e v R T i f:subst_formula f(record e v R T i)=record(mapped(st f)e)(mapped(st f)v)(st f R)(st f T)(st f i).
Proof. unfold record,CutSpine.tip,CutSpine.state;cbn [subst_formula];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,
 fact_subst,Scoped.account_sub,RuleGraph.list_sub;reflexivity. Qed.
Lemma exact_record e v R T i:RoundLogic.call template(front 6 v++[R;T;i])e=record e v R T i.
Proof. unfold RoundLogic.call,template;rewrite record_sub;reflexivity. Qed.
Lemma state_sub e R T i f:subst_formula f(state e R T i)=state(mapped(st f)e)(st f R)(st f T)(st f i).
Proof. unfold state;rewrite locals_sub;reflexivity. Qed.
Lemma state_ren e R T i f:rename_formula f(state e R T i)=state(mapped(rn f)e)(rn f R)(rn f T)(rn f i).
Proof. unfold state;rewrite locals_ren;reflexivity. Qed.
Lemma small e R T i:bounded(state e R T i).
Proof. apply locals_bounded;unfold template,record,Scoped.account;repeat first[apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|apply bounded_and|constructor]. Qed.
Lemma coordinate G v z i (idx:i<5)(eq:derives G(Eq(CutSpine.tip v)(CutSpine.tip z))):derives G(Eq(v i)(z i)).
Proof. pose(h:=CutAppBase.coordinate G [v 0;v 1;v 2;v 3;v 4][z 0;z 1;z 2;z 3;z 4]i ltac:(cbn;lia) eq_refl eq).
 destruct i as [|[|[|[|[|i]]]]];try lia;exact h. Qed.
Lemma field_room G v i (idx:i<5):derives G(Le(v i)(CutSpine.tip v)).
Proof. destruct i as [|[|[|[|[|i]]]]];try lia;unfold CutSpine.tip,CutSpine.state;cbn[codes].
 all:repeat first[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]].
Qed.
Theorem put G e v R T i (fit:derives G(Le(CutSpine.tip v)(e 5)))
 (d:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v)))
 (num:derives G(fact(e 6)(Succ(e 5))Natural[v 2;v 5]))
 (sc:derives G(Scoped.account(e 1)R i(v 5)(v 4))):derives G(state e R T i).
Proof. eapply(RoundLogic.introduce G 6 _ template _ _ v).
 - intros j h;destruct(Nat.eq_dec j 5)as [->|ne];[exact(Workspace.field _ _ _ _ _ 1 num)|].
   exact(transitive _ _ _ _ (field_room G v j ltac:(lia))fit).
 - rewrite exact_record;exact(and_intro _ _ _ d(and_intro _ _ _ num sc)).
Qed.
Theorem read G e v R T i n (raw:derives G(model(e 5)(e 6)(Succ(e 5))))
 (stored:derives G(state e R T i))(d:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v)))
 (num:derives G(fact(e 6)(Succ(e 5))Natural[v 2;n])):derives G(Scoped.account(e 1)R i n(v 4)).
Proof.
 eapply(RoundLogic.eliminate G 6 _ template[R;T;i]e _ stored);intros J f m w room data.
 cbn[map] in data;rewrite exact_record in data;rewrite Scoped.account_ren.
 pose proof(m _ d) as digit0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in digit0.
 unfold CutSpine.tip,CutSpine.state in digit0;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in digit0.
 pose proof(m _ num)as nat0;rewrite fact_rename in nat0.
 pose proof(m _ raw)as dst;rewrite model_rename in dst.
 pose(eq:=ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ (and_left _ _ _ data)digit0).
 pose(dcode:=coordinate _ w (mapped(rn f)v) 2 ltac:(lia) eq).
 pose(operand:=coordinate _ w (mapped(rn f)v) 4 ltac:(lia) eq).
 pose(nat1:=two_equal _ _ _ _ _ _ _ _ dcode(eq_reflexivity _ _)(and_left _ _ _(and_right _ _ _ data))).
 exact(Scoped.equal _ _ _ _ _ _ _ _ (ArithmeticNaturalFunctionality.natural_unique _ _ _ _ _ _ dst nat1 nat0) operand(and_right _ _ _(and_right _ _ _ data))).
Qed.
Print Assumptions read.
