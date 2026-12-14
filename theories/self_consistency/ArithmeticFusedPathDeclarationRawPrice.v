(** Reconstruct the five named operations of a dependent application
    square in one data-sized table. The supplied shift and codomain
    substitution may have been obtained in arbitrarily large observers. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticTermTowerBounds ArithmeticFusedZeroBinderPrice
 ArithmeticScopePolynomialRecovery ArithmeticShiftHeadRecovery ArithmeticShiftScope ArithmeticShiftPolynomial ArithmeticPolynomialShiftSyntax ArithmeticPairSquaring
 ArithmeticProjectedRawInput ArithmeticNeutralCommonSubstitutions ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationSquare
 ArithmeticSubstitutionCrossModel ArithmeticModelCarrier ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedPathDeclarationRawPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation witness:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation orig W R:=(model W R(Succ W)).
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs). Local Abbreviation poly:=ArithmeticPolynomialShiftSyntax.capacity.
Local Abbreviation diagram:=ArithmeticFusedPathDeclarationSquare.diagram.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition named G V W R n k u t x (mw:derives G(orig W R))(room:derives G(Le(iterate 153 V)W))(cut:derives G(Le k n))
 (su:sc G n u)(st:sc G(Succ n)t)(nn:derives G(Le n V))(uu:derives G(Le u V))(tt:derives G(Le t V))
 (op:witness G Substitute[k;u;t;x]):derives G(row W R Substitute[k;u;t;x]).
Proof.
 destruct op as [I [M [mm ss]]]. eapply(ArithmeticProjectedRawInput.observe G V n k u t _ su st cut nn uu tt);intros J f y m [T mt raw0 _ _].
 pose proof(m _ mm)as mi;rewrite model_rename in mi. pose proof(m _ ss)as s0;rewrite fact_rename in s0.
 pose(e:=ArithmeticSubstitutionCrossModel.unique _ _ _ _ _ _ _ _ _ _ mt mi raw0 s0).
 rewrite fact_rename. eapply ArithmeticModelCarrier.original_fact;[pose proof(m _ room)as r;cbn [rename_formula] in r;rewrite iterate_rename in r;exact r|exact mt|take m mw model_rename|].
 eapply ArithmeticFactTransport.transport;[|exact raw0];eqs.
Qed.
Definition shift G W R n u ur (mt:derives G(orig W R))(su:sc G n u)(op:witness G Shift[Zero;u;ur])(room:derives G(Le(poly n u)W)):
 derives G(And(row W R Shift[Zero;u;ur])(And(row W R Scope[Succ n;ur])(Le ur(ArithmeticPairSquaring.square u)))).
Proof.
 destruct su as [I [M [mi us]]], op as [J [P [mj sh]]].
 pose(bound:=ArithmeticShiftPolynomial.bound G J P u Zero ur mj sh).
 pose(s:=ArithmeticShiftHeadRecovery.recover G J P W R(ArithmeticPolynomialShiftSyntax.query n u)u Zero ur mj mt room sh
 (ArithmeticPolynomialShiftSyntax.shift_head G n Zero u ur(zero _ _)bound)).
 apply and_intro;[exact s|apply and_intro;[|exact bound]].
 eapply ArithmeticShiftScope.scope_shift;[exact mt| |exact s|].
 - eapply ArithmeticScopePolynomialRecovery.recover;[exact mi|exact mt|exact room|exact us|apply ArithmeticPolynomialShiftSyntax.input_head].
 - eapply transitive;[exact(ArithmeticPolynomialShiftSyntax.output_head G n u ur bound)|exact(ArithmeticScopePolynomialRecovery.data_cover _ _ _ room)].
Qed.
Lemma poly_height:height(poly(Var 0)(Var 1))<=256. Proof. vm_compute;lia. Qed.
Definition shift_space G v n u (nn:derives G(Le n v))(uu:derives G(Le u v)):derives G(Le(poly n u)(iterate 256 v)).
Proof. eapply transitive;[exact(ArithmeticFusedZeroBinderPrice.two _ _ ArithmeticPolynomialShiftSyntax.capacity_subst eq_refl G n u v nn uu)|apply height_monotone;exact poly_height]. Qed.
Definition table G v R n k u a B s ar br ur total
 (mt:derives G(orig(iterate 256 v)R))(cut:derives G(Le k n))(sn:derives G(Le(Succ n)v))(bb:derives G(Le B v))(aa:derives G(Le a v))(uu:derives G(Le u v))
 (sb:sc G(Succ(Succ n))B)(sa:sc G(Succ n)a)(su:sc G n u)
 (old:derives G(row(iterate 256 v)R Substitute[Zero;a;B;s]))(next:derives G(row(iterate 256 v)R Substitute[k;u;s;total]))
 (sh:witness G Shift[Zero;u;ur])(cod:witness G Substitute[Succ k;ur;B;br])(arg:derives G(row(iterate 256 v)R Substitute[k;u;a;ar])):
 derives G(diagram(iterate 256 v)R n k u a B s ar br ur total).
Proof.
 pose(nn:=ArithmeticCallBounds.ArithmeticCallBounds.forget_successor _ _ _ sn).
 pose(info:=shift G _ R n u ur mt su sh(shift_space G v n u nn uu)).
 pose(shifted:=and_left _ _ _ (and_right _ _ _ info)).
 assert(newscope:sc G(Succ n)ur)by(exists(iterate 256 v),R;split;assumption).
 assert(small:derives G(Le ur(iterate 3 v)))by(eapply transitive;[exact(and_right _ _ _ (and_right _ _ _ info))|apply product_bound;exact uu]).
 assert(co:derives G(row(iterate 256 v)R Substitute[Succ k;ur;B;br])).
 { eapply(named G(iterate 3 v)_ R(Succ n)(Succ k)ur B br mt);[rewrite <-iterate_add;apply height_monotone;lia|apply ArithmeticSuccessorDeductions.successor_monotone;exact cut|
 exact newscope|exact sb|eapply transitive;[exact sn|apply increasing]|exact small|eapply transitive;[exact bb|apply increasing]|exact cod]. }
 apply and_intro;[exact mt|apply and_intro;[exact cut|]].
 apply and_intro;[eapply ArithmeticNeutralCommonSubstitutions.scope;[exact mt|exact sb|apply ArithmeticSuccessorDeductions.successor_monotone;exact sn|exact bb]|].
 apply and_intro;[eapply ArithmeticNeutralCommonSubstitutions.scope;[exact mt|exact sa|apply successor_right;exact sn|exact aa]|].
 apply and_intro;[eapply ArithmeticNeutralCommonSubstitutions.scope;[exact mt|exact su|apply successor_right;exact nn|exact uu]|].
 repeat first [exact old|exact next|exact(and_left _ _ _ info)|exact co|exact arg|apply and_intro].
Qed.
Definition origin G I M op xs v R (mi:derives G(orig I M))(bound:derives G(Le I(iterate 256 v)))(mt:derives G(orig(iterate 256 v)R))(h:derives G(row I M op xs)):
 derives G(row(iterate 256 v)R op xs).
Proof. exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ bound mi mt h). Qed.
End ArithmeticFusedPathDeclarationRawPrice.
Print Assumptions ArithmeticFusedPathDeclarationRawPrice.table.
