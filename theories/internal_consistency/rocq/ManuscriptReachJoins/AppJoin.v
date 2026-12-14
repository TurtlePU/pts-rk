(** Dependent application calls slots 6 and 7 with the same live operand.
    The two existential results pay the physical typing, label and trace join. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticFusedSymbolicVectorClock ArithmeticTermTowerBounds.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptDeletionWalk Require Import Invariant Services Rules ApplicationData ApplicationPremises.
From ManuscriptDeletionWalk Require Abstraction Walk Application ApplicationWires ApplicationHidden ApplicationChildren
 ApplicationRule ApplicationWindow ApplicationOperand.
From ManuscriptDeletionJoint Require Six.
From ManuscriptDeletionReach Require Request Driver.
From ManuscriptReachJoins Require Same.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).

Record packet G R (p a w:env):Type:=Packet{
 fixed_bank:derives G(fixed p);
 parent:derives G(Application.parent p a w);
 rank:derives G(root p a);
 scope_rows:derives G(all_scopes p a w);
 price_rows:derives G(price p a w);
 selected:derives G(ApplicationHidden.selected p a w);
 guarded:derives G(Request.test R p(coords elim_app a)w);
 previous:forall fn,derives G(Request.goal R p(child fn a));
 visible:forall i,i<16->derives G(Le(w i)(p 25))
}.

Lemma move G J f R p a w (m:moves G J f)(data:packet G R p a w):
 packet J R(act f p)(act f a)(act f w).
Proof.
 destruct data as [E P rank0 sc fee sel guard IH fit];constructor.
 - pose proof(m _ E)as t;rewrite Abstraction.fixed_ren in t;exact t.
 - pose proof(m _ P)as t;rewrite Application.parent_ren in t;exact t.
 - pose proof(m _ rank0)as t;unfold root,LookupBanks.rows in t;cbn[rename_formula]in t;
   rewrite !fact_rename,ManuscriptErasureSubstitute.AnswerViews.sub_ren in t;exact t.
 - pose proof(m _ sc)as t;rewrite scopes_ren in t;exact t.
 - pose proof(m _ fee)as t;rewrite price_ren in t;exact t.
 - pose proof(m _ sel)as t;rewrite ApplicationHidden.selected_ren in t;exact t.
 - exact(Same.move_guard _ _ _ _ elim_app _ _ _ ltac:(cbn;auto 8)m guard).
 - intro fn;pose proof(m _ (IH fn))as t;rewrite Request.goal_ren in t.
   eapply(eq_rect _ (derives J)t _);apply ArithmeticFusedSymbolicVectorClock.value_ext;[reflexivity|].
   intros i hi;destruct fn;destruct i as [|[|[|[|[|[|[|i]]]]]]];try lia;
    unfold child,ApplicationData.fields,TypingInduction.regs;cbn[nth rename_term];rewrite ?classifier_ren;reflexivity.
 - intros i hi;exact(m _ (fit i hi)).
Qed.

Lemma call_child G R (same:Same.step R) p a w t fn (data:packet G R p a w)
 (site:derives G(details p a w t)):derives G(answer p(child fn a)(state fn a w t)).
Proof.
 destruct data as [E P rank0 sc fee sel guard IH fit].
 apply(Same.field G R same p(coords elim_app a)w(child fn a)(state fn a w t)
  CApplication(ApplicationChildren.oldfn a)(if fn then 6 else 7)
  E(and_right _ _ _ P)eq_refl ltac:(destruct fn;reflexivity)).
 - intros i hi;destruct fn;destruct i as [|[|[|[|i]]]];try lia;reflexivity.
 - intros i hi;destruct i as [|[|[|[|[|[|[|[|[|[|i]]]]]]]]]];try lia;reflexivity.
 - exact guard.
 - exact(IH fn).
 - exact(ApplicationChildren.prepare _ _ _ _ _ _ E(and_left _ _ _ P)site).
 - apply eq_reflexivity.
 - exact(ApplicationChildren.fit _ _ _ _ _ _ E site fit).
Qed.

Lemma at_wires G R (same:Same.step R) p a w v (data:packet G R p a w)
 (wires:derives G(ApplicationWires.visible p a w v)):derives G(Application.result p a w).
Proof.
 pose(env:=fixed_bank _ _ _ _ _ data).
 pose(raw:=model_at(raw_banks _ p env)10 ltac:(cbn;tauto)).
 eapply(ApplicationHidden.inspect G p a w _ raw(selected _ _ _ _ _ data)).
 intros J f m h next;rewrite Application.result_ren.
 pose proof(m _ wires)as V;rewrite ApplicationWires.visible_ren in V.
 pose(D:=move _ _ _ _ _ _ _ m data).
 destruct D as [E P rank0 sc fee sel guard IH fit].
 pose(site:=ApplicationRule.join_details _ _ _ _ _ _ P rank0 sc fee V next).
 pose(ports:=move _ _ _ _ _ _ _ m data).
 exact(Application.from_answers _ _ _ _ _ E P site fit
  (call_child _ _ same _ _ _ _ true ports site)(call_child _ _ same _ _ _ _ false ports site)).
Qed.

Theorem deduct R C (same:Same.step R)(live:Same.live R C elim_app):
 Driver.branch R(Walk.setup(Six.setup C))elim_app.
Proof.
 intros G p a w svc six head reg kids raw IH fit guard P.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p(Six.setup C))))in svc.
 pose proof(and_left _ _ _ svc)as E;rewrite fixed_sub in E.
 destruct(Six.resources _ _ _ (and_right _ _ _ svc))as [[ready widths] extra].
 pose(op:=kids 0 _ _ eq_refl);pose(arg:=kids 1 _ _ eq_refl).
 pose(old:=and_left _ _ _(and_left _ _ _ widths)).
 assert(fee:derives G(price p a w)).
 { apply(ApplicationWindow.sufficient G p a w(p 30)(and_right _ _ _ widths)).
   apply(ApplicationWindow.earlier_inputs _ _ _ _ _ op arg
    (transitive _ _ _ _ old(ArithmeticTermTowerBounds.increasing 1008 G(p 30)))).
   eapply(live _ _ _ _ _ extra ready widths E guard P).
   intros J f m z [[code size] erased];cbn[rename_formula];rewrite ArithmeticTermTowerBounds.iterate_rename.
   exact(ApplicationOperand.from_domain _ _ _ _ (m _ old)size). }
 destruct(ApplicationRule.site_data G p a w E P fee six op arg raw)as [[rank0 sc] sel].
 pose(prev:=fun fn=>match fn as side return derives G(Request.goal R p(child side a)) with
 |true=>IH 0 (ApplicationData.fields true a) eq_refl
 |false=>IH 1 (ApplicationData.fields false a) eq_refl end).
 pose(D:=Packet G R p a w E P rank0 sc fee sel guard prev fit).
 change(derives G(Application.result p a w)).
 eapply(ApplicationWires.inspect G p a w _ E(and_left _ _ _ P));intros J f m v wires;rewrite Application.result_ren.
 exact(at_wires _ _ same _ _ _ _ (move _ _ _ _ _ _ _ m D)wires).
Qed.
Print Assumptions call_child.
Print Assumptions deduct.
