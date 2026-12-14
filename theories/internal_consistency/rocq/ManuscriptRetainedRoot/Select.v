(** On the actual child selected under the retained binder, install the
    parent using its physical shape and the square-bounded operand lift. *)
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticFormulaActions ArithmeticArgumentPruning.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram TypingViews.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction LambdaRule.
From ManuscriptDeletionReach Require Request.
From ManuscriptReachInduction Require State.
From ManuscriptPricedDeletion Require Leaves.
From ManuscriptRetainedPrice Require Shell Once.
From ManuscriptRetainedEntry Require Entry View Parent.
From ManuscriptRetainedSelection Require Endpoint Charges.
From ManuscriptRetainedRoot Require Fund Cost Chosen.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation act f := (mapped(rn f)).
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation Q := Double.ceiling.
Definition answer p (w:env) grade d h:=Chosen.at_key p(w 1)(w 3)(w 4)(w 11)(w 12)(w 13)grade(Cost.limit d h).
Definition wires w d h:=let b:=Q(Once.cut_height d h) in Shell.child_caps w b b b.
Lemma wires_ren w d h f:rename_formula f(wires w d h)=wires(act f w)(rn f d)(rn f h). Proof. reflexivity. Qed.
Lemma answer_ren p w grade d h f :rename_formula f(answer p w grade d h)=
 answer(act f p)(act f w)(rn f grade)(rn f d)(rn f h). Proof. apply Chosen.ren. Qed.
Lemma move G J f a w d h (mv:TypingViews.moves G J f)(base:Charges.source G a w d h):
 Charges.source J(act f a)(act f w)(rn f d)(rn f h).
Proof. destruct base as [u m q b t k marks];constructor;first[exact(mv _ u)|exact(mv _ m)|exact(mv _ q)|
 exact(mv _ b)|exact(mv _ t)|exact(mv _ k)|exact(mv _ marks)]. Qed.

Theorem from_view G p a w t kind tail d h
 (ambient:derives G(subst_formula p Fund.ambient))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (site:View.data G p a w t)(shape:derives G(Eq(a 8)(unary(Leaves.tag kind)tail)))
 (caps:Charges.source G a w d h)(out:derives G(wires w d h))
 (trace:le G(Once.selected_height d h)(p 21))(room:le G(Cost.limit d h)(p 22)):
 derives G(answer p w(a 11)d h).
Proof.
 eapply(Endpoint.from_view _ G p a w t kind tail d h _ ambient old site shape caps trace).
 intros J f mv q data paired fee;rewrite answer_ren.
 pose proof(mv _ out)as pay;rewrite wires_ren in pay.
 pose(price:=Once.rebuild J(act f a)(act f w)(act f t)q(rn f d)(rn f h)(View.shape(View.observed data))pay fee).
 pose(written:=Parent.write _ _ _ _ _ _ data paired(transitive _ _ _ _ price(mv _ room))).
 exact(Chosen.put _ _ _ _ _ _ _ _ _ _ _ price written).
Qed.

Theorem from_packet G p a w kind tail d h
 (ambient:derives G(subst_formula p Fund.ambient))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (data:LambdaRule.packet G p a w)(reached:derives G(Request.test State.formula p(coords TypingProgram.intro_lam a)w))
 (shape:derives G(Eq(a 8)(unary(Leaves.tag kind)tail)))(caps:Charges.source G a w d h)(out:derives G(wires w d h))
 (trace:le G(Once.selected_height d h)(p 21))(room:le G(Cost.limit d h)(p 22)):
 derives G(answer p w(a 11)d h).
Proof.
 eapply(Entry.from_packet G p a w _ ambient old data reached);intros J f mv t site.
 rewrite answer_ren.
 pose proof(mv _ ambient)as fund;rewrite ArithmeticFormulaActions.rename_subst_formula in fund.
 pose proof(mv _ old)as six;rewrite TypingViews.model_ren in six.
 pose proof(mv _ shape)as key;cbn [rename_formula]in key;rewrite ArithmeticArgumentPruning.unary_rename in key.
 pose proof(mv _ out)as cap;rewrite wires_ren in cap.
 exact(from_view J(act f p)(act f a)(act f w)t kind(rn f tail)(rn f d)(rn f h)
  fund six site key(move _ _ _ _ _ _ _ mv caps)cap(mv _ trace)(mv _ room)).
Qed.
Print Assumptions from_packet.
