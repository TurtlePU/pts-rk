(** A literal HitTyping.site already carries the incoming operand certificate
    and its physical pass. The donor's processed typing supplies the other
    subject Scope, at any raw/six widths and any classifier and grade. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticNumericEnvelopes ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticPairDeductions ArithmeticTermTowerBounds.
From ManuscriptPositiveRouting Require HitTyping Settings RoundBudget.
From ManuscriptArithmeticPass Require RawViews.
From ManuscriptArithmeticTyping Require Import TypingProgram GradeInduction.
From ManuscriptCompactPassInput Require Import TypedWire ScopePrice Seed.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation env:=(nat->term).
Local Abbreviation md:=RawViews.old.
Local Ltac part h:=first [exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in part r].
Section Site.
Context (G:list formula) (e a:env) (h v F L U N x y cf cu c:term).
Context (models:derives G(HitTyping.models e))(site:HitTyping.site G e a h v F L U N x y cf cu c).
Context V H W R D E q T g (raw:derives G(md W R))(six:derives G(TypingProgram.model V R(Succ W)H))
 (processed:derives G(typed V H(a 0)D E q U T g)).
Theorem wire:derives G(Le U(Q(e 12))).
Proof.
 pose(p:=fun j=>nth j[e 12;e 13;e 10;e 11;V;H;W;R;e 16;e 17;e 18;e 19;Succ(e 4);a 8;v;Zero;
 U;N;cu;a 0;a 1;a 2;a 10;a 5;a 11;D;E;q;T;g]Zero).
 apply(TypedWire.priced _ p).
 apply and_intro;[apply and_intro;[exact(Settings.old_raw _ _ models)|exact(Settings.old_typing _ _ models)]|].
 apply and_intro;[apply and_intro;assumption|apply and_intro;[exact(Settings.phy_raw _ _ models)|]].
 apply and_intro;[exact(Settings.phy_pass _ _ models)|apply and_intro;[exact(HitTyping.operand_pass _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)|]].
 apply and_intro;[exact(and_left _ _ _(HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ site))|exact processed].
Qed.
Theorem price (funds:derives G(subst_formula e(RoundBudget.funding Var))):
 derives G(Le(ArithmeticNumericEnvelopes.ambient U)(Seed.base(e 20))).
Proof.
 rewrite RoundBudget.fund_sub in funds.
 apply(Seed.scaled G(e 12)(e 20)U);[|part funds|exact wire].
 pose(operand:=and_left _ _ _(HitTyping.operand _ _ _ _ _ _ _ _ _ _ _ _ _ _ site)).
 eapply transitive;[apply ArithmeticPairDeductions.tag_bound|apply ArithmeticDiscreteOrder.reflects;exact(and_left _ _ _ operand)].
Qed.
End Site.
Print Assumptions wire.
Print Assumptions price.
