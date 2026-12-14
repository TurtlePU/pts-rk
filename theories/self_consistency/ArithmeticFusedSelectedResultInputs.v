(** Allocate the lifted replacement and the substituted codomain directly
    from scope. Both refer to the same incoming operand under one binder. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticProjectedRawInput ArithmeticDevelopedApplicationInputs ArithmeticFusedZeroSelection
 ArithmeticShiftEnvelopes ArithmeticShiftTotality ArithmeticShiftOutputScope ArithmeticSuccessorDeductions ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare.
Module ArithmeticFusedSelectedResultInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sm:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation cap:=ArithmeticShiftEnvelopes.limit.
Definition shifted G n u result (scope:sc G n u)
 (go:forall J f v,mv G J f->wit J Shift[Zero;rn f u;v]->sc J(Succ(rn f n))v->derives J(rename_formula f result)):derives G result.
Proof.
 destruct scope as [W [R [mr scope]]].
 eapply(ArithmeticProjectedRawInput.fresh G(cap W)result);intros J f S0 m mt;rewrite ArithmeticShiftEnvelopes.limit_rename in mt.
 pose proof(m _ mr)as ms;rewrite model_rename in ms. pose proof(m _ scope)as ss;rewrite fact_rename in ss.
 eapply ex_elim;[exact(ArithmeticShiftTotality.shift_total J(rn f W)(rn f R)(cap(rn f W))S0(rn f n)Zero(rn f u)ms mt (reflexive _ _)(zero _ _)ss)|].
 unfold shift_formula;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 match goal with |-derives (?V::?K) _=>pose(more:=ArithmeticSourceModelWitnesses.under_binder J V);
 pose proof(and_right _ _ _ (and_right _ _ _ (here K V)))as sh;pose(M:=V::K)end.
 pose(g:=fun j=>S(f j));pose(merged:=join _ _ _ _ _ m more).
 pose proof(merged _ mr)as m0;rewrite model_rename in m0. pose proof(merged _ scope)as s0;rewrite fact_rename in s0.
 pose proof(more _ mt)as m1;change (derives M (rename_formula S(model(cap(rn f W))S0(Succ(cap(rn f W)))))) in m1;rewrite model_rename in m1;cbn [rename_term] in m1;rewrite !ArithmeticShiftEnvelopes.limit_rename,!rename_term_comp in m1.
 change (derives M (fact(rn S S0)(Succ(rn S(cap(rn f W))))Shift[Zero;rn S(rn f u);Var 0])) in sh;rewrite ArithmeticShiftEnvelopes.limit_rename in sh;repeat rewrite rename_term_comp in sh.
 eapply(go M g(Var 0)merged);[exists(cap(rn g W)),(rn S S0);split;[exact m1|exact sh]|exists(cap(rn g W)),(rn S S0);split;[exact m1|]].
 exact(ArithmeticShiftOutputScope.output_scope M(rn g W)(rn g R)(cap(rn g W))(rn S S0)(rn g n)Zero(rn g u)(Var 0)m0 m1(reflexive _ _)(zero _ _)s0 sh).
Qed.
Theorem codomain G n k u B result (cut:derives G(Le k n))(su:sc G n u)(sb:sc G(Succ(Succ n))B)
 (go:forall J f ur br,mv G J f->wit J Shift[Zero;rn f u;ur]->wit J Substitute[Succ(rn f k);ur;rn f B;br]->derives J(rename_formula f result)):derives G result.
Proof.
 eapply(shifted G n u result su);intros J f v m sh sv.
 pose(C:=ArithmeticFusedZeroSelection.sum[Succ(rn f n);v;rn f B]).
 eapply(ArithmeticProjectedRawInput.observe J C(Succ(rn f n))(Succ(rn f k))v(rn f B)(rename_formula f result)sv(sm _ _ _ _ _ m sb));
 [apply ArithmeticSuccessorDeductions.successor_monotone;exact(m _ cut)|unfold C;ArithmeticFusedZeroSelection.pick|unfold C;ArithmeticFusedZeroSelection.pick|unfold C;ArithmeticFusedZeroSelection.pick|].
 intros K g br more made;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose(op:=ArithmeticDevelopedApplicationInputs.raw _ _ _ _ _ _ _ made);cbn [rename_term] in op;repeat rewrite rename_term_comp in op.
 pose(old:=wm _ _ _ _ _ more sh);cbn [map rename_term] in old;rewrite rename_term_comp in old.
 exact(go K _ (rn g v)br(join _ _ _ _ _ m more)old op).
Qed.
End ArithmeticFusedSelectedResultInputs.
Print Assumptions ArithmeticFusedSelectedResultInputs.codomain.
