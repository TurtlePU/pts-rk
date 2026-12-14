(** Price only the data used to create the hidden product classifier. Its
    value is bounded by the 76-level raw substitution value estimate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeViews ArithmeticBinaryConstructors ArithmeticTermTowerBounds
 ArithmeticProjectedRawInput ArithmeticDevelopedRawValueBound ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptErasureSubstitute Require RawWrites AnswerViews.
From ManuscriptDeletionWalk Require Import Invariant Rules Services ApplicationData ApplicationScope.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation act f:=(mapped(rn f)). Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Definition old_type(a:env):=classifier a(a 5)(a 6).
Definition base(a w:env):=Add(Add(a 0)(old_type a))(Add(a 8)(w 5)).
Definition price(p a w:env):=And(Le(it 74(it 2(base a w)))(p 20))(And(Le(it 153(p 20))(p 12))(Le(p 14)(p 16))).
Lemma price_ren p a w f:rename_formula f(price p a w)=price(act f p)(act f a)(act f w).
Proof. unfold price;cbn[rename_formula];rewrite !ArithmeticTermTowerBounds.iterate_rename;unfold base,old_type;
 cbn[rn];rewrite classifier_ren;reflexivity. Qed.
Definition all_scopes(p a w:env):=And(RawWrites.scoped(p 12)(p 13)(Succ(w 1))(old_type a))(scoped p a w).
Lemma scopes_ren p a w f:rename_formula f(all_scopes p a w)=all_scopes(act f p)(act f a)(act f w).
Proof. unfold all_scopes,scoped,LookupBanks.rows;cbn[rename_formula];rewrite AnswerViews.scope_ren,!fact_rename;
 unfold old_type;rewrite classifier_ren;reflexivity. Qed.
Record sizes G (a w:env):Type:=Sizes{
 depth:derives G(Le(a 0)(base a w)); product:derives G(Le(old_type a)(base a w));
 argument:derives G(Le(a 8)(base a w)); operand_size:derives G(Le(w 5)(base a w))}.
Definition fields G a w:sizes G a w.
Proof.
 pose(a0:=Add(a 0)(old_type a));pose(z:=Add(a 8)(w 5)).
 pose(l:=ArithmeticAdditionCancellation.extend_right G a0 z);pose(r:=ArithmeticDigitBounds.extend_left G a0 z).
 constructor;first[exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G (a 0)(old_type a))l)|
 exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G (a 0)(old_type a))l)|
 exact(transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G (a 8)(w 5))r)|
 exact(transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G (a 8)(w 5))r)].
Qed.
Definition inclusion G p a w (fee:derives G(price p a w)):derives G(Le(base a w)(p 20)).
Proof. eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 2)|].
 eapply transitive;[apply(ArithmeticTermTowerBounds.increasing 74)|exact(and_left _ _ _ fee)]. Defined.
Lemma shorter G a w (E:derives G(Eq(a 0)(Succ(w 1)))):derives G(Le(w 1)(base a w)).
Proof. exact(ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ E(depth _ _ _(fields G a w)))). Qed.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Theorem scopes G p a w(env:derives G(fixed p))(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (op:derives G(TypingInduction.judgment p(child true a)))(arg:derives G(TypingInduction.judgment p(child false a)))
 (req:derives G(request p(coords elim_app a)w))(fee:derives G(price p a w)):derives G(all_scopes p a w).
Proof.
 pose(b:=raw_banks _ p env);pose(src:=model_at b 0 ltac:(simpl;auto));pose(dst:=model_at b 10 ltac:(simpl;tauto)).
 pose(F:=fields G a w);pose(limit:=transitive _ _ _ _ (ArithmeticTermTowerBounds.monotone 153 _ _ _ (inclusion _ _ _ _ fee))
 (and_left _ _ _(and_right _ _ _ fee))).
 pose(space:=transitive _ _ _ _(ArithmeticProjectedRawInput.low_cost G(base a w))limit).
 assert(d:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 pose(ty:=recover G true (p 0)(p 1)(p 3)(p 2)(p 12)(p 13)(base a w)(a 0)(a 1)(a 2)(a 9)(a 7)(old_type a)(a 13)
 src old op dst space(depth _ _ _ F)(product _ _ _ F)).
 pose(v:=recover G false (p 0)(p 1)(p 3)(p 2)(p 12)(p 13)(base a w)(a 0)(a 1)(a 2)(a 10)(a 8)(a 5)(a 11)
 src old arg dst space(depth _ _ _ F)(argument _ _ _ F)).
 assert(current:derives G(operand p w))by(part req).
 pose(u:=recover G false (p 14)(p 15)(p 12)(p 13)(p 12)(p 13)(base a w)(w 1)(w 3)(w 4)(w 9)(w 5)(w 7)(w 8)
 dst(receiver _ p 0 _ eq_refl env)(and_left _ _ _ current)dst space(shorter _ _ _ d)(operand_size _ _ _ F)).
 pose(pi:=two_equal _ _ _ _ _ _ _ _ d(eq_reflexivity _ _)ty);pose(arg0:=two_equal _ _ _ _ _ _ _ _ d(eq_reflexivity _ _)v).
 pose(body:=and_right _ _ _(ArithmeticScopeViews.node_children _ ArithmeticBinaryConstructors.PiNode _ _ _ _ _ dst pi)).
 exact(and_intro _ _ _ pi(and_intro _ _ _ body(and_intro _ _ _ arg0 u))).
Qed.
Print Assumptions scopes.
