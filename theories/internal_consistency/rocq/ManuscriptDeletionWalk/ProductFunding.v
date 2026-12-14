(** Pay the family cut from the old physical product and the current
    operand. Its substituted size is recovered inside the deduction. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticProjectedRawInput ArithmeticDevelopedRawValueBound
 ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticSubstitutionModelRecovery.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction ErasureFunctionViews.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptProbeTelescope Require WeakRows.
From ManuscriptOperandWeakening Require CertificatePrice.
From AgreementIntegration Require AgreementRebase.
From ManuscriptDeletionWalk Require Import Invariant Rules Services.
From ManuscriptDeletionWalk Require ApplicationScope Product ProductRule FamilyCut Walk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Definition funds(p:env):=And(Le(p 0)(p 30))(Le(it 1280(p 30))(p 12)).
Definition active(p w:env):=And(FamilyCut.has(p 14)(p 15)(w 1)(w 5))
 (Le(w 5)(CertificatePrice.allowance(p 30)(Succ(p 0)))).
Lemma small_operand G p w(old:derives G(Le(p 0)(p 30)))(op:derives G(active p w)):
 derives G(Le(w 5)(it 32(p 30))).
Proof.
 pose(s:=fun i=>match i with 0=>p 30|_=>p 0 end).
 pose proof(ArithmeticTermTowerBounds.expression_bound (Exp(Exp(Add(Var 0)(Succ(Var 1)))))G s(p 30)
  ltac:(intros [|i];first[apply reflexive|exact old]))as bound.
 eapply transitive;[exact(and_right _ _ _ op)|];eapply transitive;[exact bound|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Definition physical(p a:env):=fact(p 1)(Succ(p 0))ArithmeticCheckerProgram.Rule(WeakRows.head ax_pi a).
Lemma cap G p a w (D:ProductRule.site G p a w)(old:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (head:derives G(physical p a))(fee:derives G(funds p))(live:derives G(active p w)):
 derives G(Le(w 11)(it 108(p 30))).
Proof.
 destruct D as [E P N fits];pose(req:=and_left _ _ _ P).
 pose(v:=p 30);pose(b:=it 32 v);pose(t:=prod(a 3)(a 4)(a 5)(a 6)).
 pose(banks:=raw_banks _ p E);pose(R:=model_at banks 10 ltac:(simpl;tauto));pose(S0:=model_at banks 0 ltac:(simpl;auto)).
 pose(V:=receiver _ p 0 _ eq_refl E);pose(B0:=and_left _ _ _ fee).
 pose(inc:=transitive _ _ _ _ B0(ArithmeticTermTowerBounds.increasing 32 G v)).
 pose(n0:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 0 head)inc).
 pose(term0:=transitive _ _ _ _(Workspace.field _ _ _ _ _ 4 head)inc).
 assert(N0:derives G(Eq(a 0)(Succ(w 1))))by(part req).
 assert(kn:derives G(Le(w 2)(w 1)))by(part req).
 assert(operand0:derives G(operand p w))by(part req).
 assert(full:derives G(cut p w(w 5)t(w 11)))by(part req).
 pose(n:=ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ N0 n0)).
 assert(space:derives G(Le(ArithmeticSubstitutionModelRecovery.syntax_limit b)(p 12))).
 { eapply transitive;[apply ArithmeticProjectedRawInput.low_cost|]. unfold b,v;rewrite <-ArithmeticTermTowerBounds.iterate_add.
   eapply transitive;[|exact(and_right _ _ _ fee)];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 pose(ts:=ApplicationScope.recover G false(p 0)(p 1)(p 3)(p 2)(p 12)(p 13)b(a 0)(a 1)(a 2)
  (node CProduct[a 3;a 4;a 5;a 6])t(sort(a 10))Zero S0 old head R space n0 term0).
 pose(usmall:=small_operand G p w B0 live).
 pose(us:=ApplicationScope.recover G false(p 14)(p 15)(p 12)(p 13)(p 12)(p 13)b(w 1)(w 3)(w 4)(w 9)(w 5)(w 7)(w 8)
  R V(and_left _ _ _ operand0)R space n usmall).
 assert(scoped:ArithmeticProjectedRawInput.scoped G(Succ(w 1))t).
 { exists(p 12),(p 13);split;[exact R|exact(two_equal _ _ _ _ _ _ _ _ N0(eq_reflexivity _ _)ts)]. }
 assert(op:ArithmeticProjectedRawInput.scoped G(w 1)(w 5))by(exists(p 12),(p 13);split;[exact R|exact us]).
 pose(hi:=ArithmeticTermTowerBounds.increasing 2 G b).
 exact(ArithmeticDevelopedRawValueBound.at_value G(p 12)(p 13)b(w 1)(w 2)(w 5)t(w 11)R full op scoped kn
  (transitive _ _ _ _ n hi)(transitive _ _ _ _ usmall hi)(transitive _ _ _ _ term0 hi)).
Qed.
Definition access C:=forall G p a w,derives G(subst_formula p C)->ProductRule.site G p a w->
 derives G(physical p a)->derives G(And(funds p)(active p w)).
Theorem deduct C (supply:access C):branch(Walk.setup C)ax_pi.
Proof.
 intros G p a w ambient old head registers children original I fit req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p C)))in ambient.
 pose proof(and_left _ _ _ ambient)as E;rewrite fixed_sub in E.
 pose(b:=raw_banks _ p E);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc).
 pose(gr:=and_intro _ _ _ (cp _ _(original 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original 1 _ _ eq_refl))
 (and_intro _ _ _ (cp _ _(original 2 _ _ eq_refl))(cp _ _(original 3 _ _ eq_refl))))).
 pose(D:=ProductRule.Site G p a w E req gr fit).
 pose(data:=supply _ _ _ _(and_right _ _ _ ambient)D head).
 pose(F:=and_left _ _ _ data);pose(A:=and_right _ _ _ data);pose(size:=cap G p a w D old head F A).
 pose(raw:=model_at b 10 ltac:(simpl;tauto));pose(M:=receiver _ p 0 _ eq_refl E).
 pose(copy:=fun xs(d:derives G(fact(p 1)(Succ(p 0))Code xs))=>
 AgreementRebase.store G(p 3)(p 2)(p 0)(p 1)(p 12)(p 13)(p 14)(p 15)Code xs
 (model_at b 0 ltac:(simpl;auto))raw inc old M(receiver _ p 10 _ eq_refl E)d).
 assert(depth:derives G(Eq(a 0)(Succ(w 1))))by(part (and_left _ _ _ req)).
 pose(dom:=transport_input _ _ _ _ _ _ _ _ depth(eq_reflexivity _ _)(copy _ (children 1 _ _ eq_refl))).
 pose(cod:=transport_input _ _ _ _ _ _ _ _ (successor _ _ _ depth)(eq_reflexivity _ _)(copy _ (children 2 _ _ eq_refl))).
 pose(n:=ArithmeticCallBounds.forget_successor _ _ _(left_equality _ _ _ _ depth(registers 0 ltac:(cbn;lia)))).
 pose(dn:=transitive _ _ _ _ n(transitive _ _ _ _ (and_left _ _ _ F)(ArithmeticTermTowerBounds.increasing 108 G(p 30)))).
 assert(room:derives G(Le(it 512(it 108(p 30)))(p 12))).
 { rewrite <-ArithmeticTermTowerBounds.iterate_add;eapply transitive;[|exact(and_right _ _ _ F)];apply ArithmeticTermTowerBounds.height_monotone;lia. }
 change(derives G(ProductRule.result p a w)).
 eapply(FamilyCut.read G(p 14)(p 15)(w 1)(w 5)_ (and_left _ _ _ A));intros J f m z active0;rewrite ProductRule.result_ren.
 pose proof(m _ dom)as left;pose proof(m _ cod)as right;rewrite erases_ren in left,right.
 pose proof(m _ room)as fee;cbn[rename_formula]in fee;rewrite ArithmeticTermTowerBounds.iterate_rename in fee.
 exact(ProductRule.at_cut J _ _ _ z _ (ProductRule.move _ _ _ _ _ _ m D)(and_intro _ _ _ left right)active0(m _ dn)(m _ size)fee).
Qed.
Print Assumptions cap.
Print Assumptions deduct.
