(** Decode the two depth numerals at a particular digit of the physical tape. *)
From Stdlib Require Import List Lia.
From ManuscriptCutTip Require TipState.
From ManuscriptFormationGraph Require CutSpine RuleGraph.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptPassRounds Require Import RoundPath.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticTowerRowSyntax ArithmeticNaturalFunctionality ArithmeticTypedSourceApplicationRules
 ArithmeticFiniteComprehension ArithmeticFiniteChoiceConstruction ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation st:=subst_term.
Local Abbreviation digit:=ArithmeticBoundedDigits.digitF.
Definition num(e:env) a n:=fact(e 6)(Succ(e 5))Natural[a;n].
Definition tracks (cut:bool) x u:=if cut then Eq Zero Zero else Eq x u.
Definition nums cut (e v:env) n m u:=And(num e(v 0)n)(And(num e(v 2)m)(tracks cut (v 4) u)).
Definition record cut (e v:env) T i n m u:=And(digit T(Succ(CutSpine.word e))i(CutSpine.tip v))(nums cut e v(Add n i)(Add m i)u).
Definition template cut:=record cut (tailvars 10)Var(Var 5)(Var 6)(Var 7)(Var 8)(Var 9).
Definition state cut (e:env) T i n m u:=locals 5(e 5)(template cut)[T;i;n;m;u]e.
Lemma record_sub cut e v T i n m u f:subst_formula f(record cut e v T i n m u)=
 record cut (mapped(st f)e)(mapped(st f)v)(st f T)(st f i)(st f n)(st f m)(st f u).
Proof. destruct cut;unfold record,nums,num,tracks,CutSpine.tip,CutSpine.state;cbn [subst_formula];
 rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst,RuleGraph.list_sub,!fact_subst;reflexivity. Qed.
Lemma exact_record cut e v T i n m u:RoundLogic.call(template cut)(front 5 v++[T;i;n;m;u])e=record cut e v T i n m u.
Proof. unfold RoundLogic.call,template;rewrite record_sub;reflexivity. Qed.
Lemma small cut e T i n m u:bounded(state cut e T i n m u).
Proof. apply locals_bounded;destruct cut;unfold template,record,nums,num,tracks;repeat first[apply ArithmeticBoundedDigits.digit_bounded|apply fact_bounded|constructor]. Qed.
Lemma state_sub cut e T i n m u f:subst_formula f(state cut e T i n m u)=state cut (mapped(st f)e)(st f T)(st f i)(st f n)(st f m)(st f u).
Proof. unfold state;rewrite locals_sub;reflexivity. Qed.
Lemma state_ren cut e T i n m u f:rename_formula f(state cut e T i n m u)=state cut (mapped(rn f)e)(rn f T)(rn f i)(rn f n)(rn f m)(rn f u).
Proof. unfold state;rewrite locals_ren;reflexivity. Qed.
Lemma nums_ren cut e v n m u f:rename_formula f(nums cut e v n m u)=nums cut (mapped(rn f)e)(mapped(rn f)v)(rn f n)(rn f m)(rn f u).
Proof. destruct cut;unfold nums,num,tracks;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Theorem put G cut e v T i n m u (fit:derives G(Le(CutSpine.tip v)(e 5)))
 (d:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v)))(values:derives G(nums cut e v(Add n i)(Add m i)u)):
 derives G(state cut e T i n m u).
Proof. eapply(RoundLogic.introduce G 5 _ (template cut)[T;i;n;m;u]e v).
 - intros j h;exact(transitive _ _ _ _ (TipState.field_room G v j h)fit).
 - rewrite exact_record;exact(and_intro _ _ _ d values).
Qed.
Theorem read G cut e v T i n m u (paid:derives G(state cut e T i n m u))
 (d:derives G(digit T(Succ(CutSpine.word e))i(CutSpine.tip v))):derives G(nums cut e v(Add n i)(Add m i)u).
Proof.
 eapply(RoundLogic.eliminate G 5 _ (template cut)[T;i;n;m;u]e _ paid);intros J f move w fit data.
 cbn [map]in data;rewrite exact_record in data;rewrite nums_ren.
 pose proof(move _ d)as h;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in h.
 unfold CutSpine.tip,CutSpine.state in h;rewrite ArithmeticTypedSourceApplicationRules.codes_rename in h.
 pose(eq:=ArithmeticTowerRowSyntax.digit_unique _ _ _ _ _ _ (and_left _ _ _ data)h).
 pose(a:=TipState.coordinate J w (mapped(rn f)v) 0 ltac:(lia) eq).
 pose(b:=TipState.coordinate J w (mapped(rn f)v) 2 ltac:(lia) eq).
 pose(c:=TipState.coordinate J w (mapped(rn f)v) 4 ltac:(lia) eq).
 pose(pair:=and_right _ _ _ data);apply and_intro.
 - exact(two_equal _ _ _ _ _ _ _ _ a(eq_reflexivity _ _)(and_left _ _ _ pair)).
 - apply and_intro;[exact(two_equal _ _ _ _ _ _ _ _ b(eq_reflexivity _ _)(and_left _ _ _(and_right _ _ _ pair)))|].
   destruct cut;[apply eq_reflexivity|exact(ArithmeticEquality.transitivity _ _ _ _ (ArithmeticEquality.symmetry _ _ _ c)(and_right _ _ _(and_right _ _ _ pair)))].
Qed.
