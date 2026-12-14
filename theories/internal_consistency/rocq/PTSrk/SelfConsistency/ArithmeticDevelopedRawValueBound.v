(** The substitution certificate bounds the value more tightly than its
    checking table. Two actual substitutions can thus precede one original
    sweep window, even with a replacement shifted under binders. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticRawSubstitutionModelSyntax ArithmeticRawSubstitutionModels ArithmeticSubstitutionModelRecovery ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax
 ArithmeticRawSubstitutionBounds ArithmeticSubstitutionCrossModel ArithmeticProjectedRawInput ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds
 ArithmeticDevelopedReadFieldBounds ArithmeticSuccessorDeductions.
Module ArithmeticDevelopedRawValueBound.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=iterate. Local Opaque iterate.
Local Abbreviation low:=ArithmeticSubstitutionModelRecovery.syntax_limit. Local Abbreviation offsets:=ArithmeticRawSubstitutionModelSyntax.offsets.
Local Abbreviation power:=ArithmeticRawSubstitutionBounds.exponent. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation raw W R k u t y:=(fact R(Succ W)Substitute[k;u;t;y]).
Definition output B n t:=Exp(power(offsets B)n t).
Lemma output_ren B n t f:rn f(output B n t)=output(rn f B)(rn f n)(rn f t).
Proof. unfold output;cbn[rename_term];rewrite ArithmeticRawSubstitutionBounds.exponent_rename,ArithmeticRawSubstitutionModelSyntax.offsets_rename;reflexivity. Qed.
Lemma output_sub B n t f:subst_term f(output B n t)=output(subst_term f B)(subst_term f n)(subst_term f t).
Proof. unfold output;cbn[subst_term];rewrite ArithmeticRawSubstitutionBounds.exponent_subst,ArithmeticRawSubstitutionModelSyntax.offsets_subst;reflexivity. Qed.
Lemma certificate G P W R n k u t y
 (mp:derives G(model(ArithmeticRawSubstitutionSetup.target_bound P)(ArithmeticRawSubstitutionSetup.target_table P)(Succ(ArithmeticRawSubstitutionSetup.target_bound P))))
 (mr:derives G(model W R(Succ W)))(actual:derives G(raw W R k u t y))(cert:derives G(ArithmeticRawSubstitutionSyntax.certificate P n k u t)):
 derives G(Le y(Exp(ArithmeticRawSubstitutionSyntax.power P n t))).
Proof.
 eapply ex_elim;[exact cert|].
 match goal with |-derives (?F::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);pose(h:=here L F)end.
 pose proof(m _ mp)as p0;rewrite model_rename in p0.
 pose proof(m _ mr)as r0;rewrite model_rename in r0.
 pose proof(m _ actual)as a0;rewrite fact_rename in a0.
 pose(stored:=and_right _ _ _ (and_right _ _ _ h)).
 pose(eq0:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ (rn S k)(rn S u)(rn S t)(Var 0)(rn S y)p0 r0 stored a0).
 exact(left_equality _ _ _ _ eq0(and_left _ _ _ h)).
Qed.
Lemma package G B S0 W R n k u t y
 (pkg:derives G(ArithmeticRawSubstitutionModelSyntax.package B S0 n u k t))(mr:derives G(model W R(Succ W)))(actual:derives G(raw W R k u t y)):
 derives G(Le y(output B n t)).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pkg];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?F::?L) _=>pose(f:=fun i=>5+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G (ArithmeticRawSubstitutionModelSyntax.storage B) F);pose(h:=here L F)end.
 pose proof(m _ mr)as m0;rewrite model_rename in m0.
 pose proof(m _ actual)as a0;rewrite fact_rename in a0.
 cbn[rename_formula];rewrite output_ren.
 pose(tail0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))).
 exact(certificate _ (ArithmeticRawSubstitutionModelSyntax.instance(rn f B)(rn f S0)(rn f n)(rn f u)(Var 4)(Var 3)(Var 2)(Var 1)(Var 0))
 _ _ _ _ _ _ _ (and_left _ _ _ tail0)m0 a0(and_right _ _ _ tail0)).
Qed.
Lemma cost G v n t (nn:derives G(Le n(it 2 v)))(tt0:derives G(Le t(it 2 v))):
 derives G(Le(output(low(it 2 v))n t)(it 74(it 2 v))).
Proof.
 pose(s:=fun i=>match i with 0=>it 2 v|1=>n|_=>t end).
 pose proof(ArithmeticDevelopedReadFieldBounds.expression (output(low(Var 0))(Var 1)(Var 2))G s v ltac:(intros [|[|i]];[apply reflexive|exact nn|exact tt0]))as h.
 rewrite output_sub,ArithmeticSubstitutionModelRecovery.syntax_limit_subst in h.
 exact h.
Qed.
Theorem at_value G W R v n k u t y (mr:derives G(model W R(Succ W)))(actual:derives G(raw W R k u t y))
 (su:sc G n u)(st:sc G(Succ n)t)(cut:derives G(Le k n))(nn:derives G(Le n(it 2 v)))(uu:derives G(Le u(it 2 v)))(tt0:derives G(Le t(it 2 v))):
 derives G(Le y(it 74(it 2 v))).
Proof.
 eapply transitive;[|exact(cost G v n t nn tt0)].
 pose(B:=it 2 v);eapply(ArithmeticProjectedRawInput.fresh G(low B));intros J f S0 more ms.
 rewrite ArithmeticSubstitutionModelRecovery.syntax_limit_rename in ms;cbn[rename_formula];rewrite output_ren,ArithmeticSubstitutionModelRecovery.syntax_limit_rename.
 pose(A:=rn f B).
 assert(s0:derives J(fact S0(Succ(low A))Scope[rn f n;rn f u])).
 { eapply ArithmeticProjectedRawInput.small;[exact ms|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more su)|apply successor_right;exact(more _ nn)|apply successor_right;exact(more _ uu)|apply reflexive]. }
 assert(s1:derives J(fact S0(Succ(low A))Scope[Succ(rn f n);rn f t])).
 { eapply ArithmeticProjectedRawInput.small;[exact ms|exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ more st)|apply ArithmeticSuccessorDeductions.successor_monotone;exact(more _ nn)|apply successor_right;exact(more _ tt0)|apply reflexive]. }
 pose(pkg:=ArithmeticRawSubstitutionModels.construct J(low A)S0(rn f n)(rn f u)(rn f k)(rn f t)ms(more _ cut)s1 s0).
 pose proof(more _ mr)as m0;rewrite model_rename in m0;pose proof(more _ actual)as a0;rewrite fact_rename in a0.
 exact(package _ _ _ _ _ _ _ _ _ _ pkg m0 a0).
Qed.
End ArithmeticDevelopedRawValueBound.
Print Assumptions ArithmeticDevelopedRawValueBound.at_value.
