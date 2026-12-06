(** Install the compact binder handler into the six-rule induction alongside
    the existing product, application, conversion, sort and variable cases. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassTelescope Require SurvivorStep.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptProbeTelescope Require TypingInduction.
From ManuscriptOperandWeakening Require Install.
From ManuscriptDeletionWalk Require Import Invariant Services Rules Abstraction Binder AbstractionView LambdaRule.
From ManuscriptDeletionWalk Require Walk Sort VariableRule.
From ManuscriptDeletionJoint Require Six.
From ManuscriptCompactBinder Require Lambda.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation act f:=(RoundLogic.mapped(rename_term f)).
Local Abbreviation le G a b:=(derives G(Le a b)).
Record local G p a w t (d:env):Type:=Local {
 site:SurvivorStep.site G(bank p)(w 1)(w 2)(a 1)(w 3)(w 5)(t 5)(a 5)(t 0);
 raw:derives G(model(d 0)(d 1)(Succ(d 0)));six:derives G(TypingProgram.model(d 2)(d 1)(Succ(d 0))(d 3));
 erased:derives G(fact(d 3)(Succ(d 2))Code[w 1;t 0;d 4]);
 classifier:derives G(LookupBanks.rows(bank p)8 Shift[Zero;w 7;d 5]);
 fields:Install.fit G(d 6)(Lambda.fields a w(classified t(d 5)));
 raw_fee:le G(it 512(d 6))(p 12);six_fee:le G(it 512(d 6))(p 14);label_fee:le G(it 30(d 6))(p 16)
}.
Definition access C:=forall G p a w t Z,derives G(subst_formula p C)->packet G p a w->
 derives G(shapes a w t)->derives G(wires p a w t)->derives G(shifts p a w t)->
 (forall J f,moves G J f->forall d,local J(act f p)(act f a)(act f w)(act f t)d->derives J(rename_formula f Z))->derives G Z.
Lemma physical_ren p a w t f:rename_formula f(shifts p a w t)=shifts(act f p)(act f a)(act f w)(act f t).
Proof. unfold shifts,LookupBanks.rows;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma after_read C (supply:access C) G p a w t (ambient:derives G(subst_formula p C))
 (data:packet G p a w)(ih:derives G(goal p(body_row a)))(shape:derives G(shapes a w t))
 (wire:derives G(wires p a w t))(physical:derives G(shifts p a w t)):
 derives G(answer p(coords intro_lam a)w).
Proof.
 eapply(supply _ _ _ _ _ _ ambient data shape wire physical);intros J f m d ent.
 destruct(LambdaRule.move _ _ _ _ _ _ m data)as [[[[E R] rank] body] fits].
 pose proof(m _ shape)as sh;rewrite shapes_ren in sh;pose proof(m _ wire)as wr;rewrite wires_ren in wr.
 pose proof(m _ physical)as phy;rewrite physical_ren in phy.
 destruct ent as [sit raw0 six0 er ty paid ur xr yr].
 pose(out:=Lambda.write J(act f p)(act f a)(act f w)(classified(act f t)(d 5))(d 6)(d 0)(d 1)(d 2)(d 3)(d 4)
 E R sh rank wr phy (LambdaRule.ih_move _ _ _ _ _ m ih)fits sit raw0 six0 er ty paid ur xr yr).
 rewrite answer_ren;unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out.
Qed.
Theorem deduct C (supply:access C):branch(Walk.setup C)intro_lam.
Proof.
 intros G p a w service M head locals children original IH fit req.
 change(derives G(And(subst_formula p(fixed Var))(subst_formula p C)))in service.
 pose proof(and_left _ _ _ service)as env0;rewrite fixed_sub in env0.
 pose(ambient:=and_right _ _ _ service:derives G(subst_formula p C)).
 pose(b:=raw_banks _ p env0);pose(inc:=transitive _ _ _ _(sz _ _ b)(zw _ _ b)).
 pose(cp:=LookupBanks.copy _ _ b 0 10 ltac:(simpl;auto)ltac:(simpl;tauto)inc).
 pose(rr:=and_intro _ _ _ (cp _ _(original 0 _ _ eq_refl))(and_intro _ _ _ (cp _ _(original 1 _ _ eq_refl))(cp _ _(original 2 _ _ eq_refl)))).
 assert(data:packet G p a w)by exact(env0,req,rr,children 0 _ _ eq_refl,fit).
 pose(ih:=IH 0 _ eq_refl).
 eapply(AbstractionView.inspect G p a w _ env0(and_left _ _ _ req));intros J f m t sh wire phys;rewrite answer_ren.
 pose proof(m _ ambient)as funding;rewrite ArithmeticFormulaActions.rename_subst_formula in funding.
 pose(out:=after_read C supply J(act f p)(act f a)(act f w)t funding(LambdaRule.move _ _ _ _ _ _ m data)
 (LambdaRule.ih_move _ _ _ _ _ m ih)sh wire phys).
 unfold answer,Invariant.rows,mapped;repeat rewrite head_ren by(cbn;auto 8);exact out.
Qed.
Theorem run S (bind:access(Six.setup S))(active:Six.operand S) G p x
 (six0:derives G(TypingProgram.model(p 0)(p 2)(Succ(p 3))(p 1)))
 (E:derives G(fixed p))(fund:derives G(subst_formula p(Six.setup S)))(old:derives G(TypingInduction.judgment p x)):
 derives G(goal p x).
Proof.
 refine(Rules.run(Walk.setup(Six.setup S)) _ G p x six0 _ old).
 - intros k h;destruct k;cbn in h;try solve[exfalso;intuition discriminate].
   + exact(Walk.with_funding _ _ Sort.deduct).
   + exact(Walk.with_funding _ _ VariableRule.deduct).
   + exact(Six.product _ active).
   + exact(deduct _ bind).
   + exact(Six.application _ active).
   + exact(Six.conversion_case _ active).
 - change(derives G(And(subst_formula p(fixed Var))(subst_formula p(Six.setup S)))).
   rewrite fixed_sub;exact(and_intro _ _ _ E fund).
Qed.
Print Assumptions deduct.
Print Assumptions run.
