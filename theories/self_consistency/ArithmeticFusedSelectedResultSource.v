(** Follow a product-valued signed application after its argument has
    physically been copied.  Its own typing rule supplies the codomain,
    the two needed scopes, the original substitution and its read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticOriginalApplicationOccurrences ArithmeticNormalizedApplicationOrigin ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets ArithmeticProjectedRawInput
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedSelectedResultInputs ArithmeticFusedSelectedResultProduct
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticScopeCarrier ArithmeticFusedZeroSelection ArithmeticTypedModelSyntax ArithmeticNeutralScopeInputs
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedResultSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation scope:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sm:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation pi:=(binary TPi). Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation srt:=(unary TSort).
Local Abbreviation extctx:=(binary GExtend). Local Abbreviation room:=ArithmeticScopeCarrier.scope_limit.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation output:=ArithmeticFusedSelectedResultProduct.output.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in field v].
Local Ltac take m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition slices G P n D a U B cb result (M:derives G(conditions P))(ta:derives G(ty P(Succ n)D a U))(tb:derives G(ty P(Succ(Succ n))(extctx D U)B(srt cb)))
 (go:forall J f,mv G J f->scope J(Succ(rn f n))(rn f a)->scope J(Succ(Succ(rn f n)))(rn f B)->derives J(rename_formula f result)):derives G result.
Proof.
 pose(W:=ArithmeticFusedZeroSelection.sum[syntax_bound P;room(normal_bound P)]).
 eapply(ArithmeticSourceModelWitnesses.with_model G W result);intros J f R N T A m _ _ _ _ mp.
 pose(Q:=ArithmeticTypedModelSyntax.instance(rn f W)R N T A);pose(P1:=rename_parameters f P).
 assert(space:derives J(And(Le(syntax_bound P1)(syntax_bound Q))(Le(room(normal_bound P1))(syntax_bound Q)))).
 { apply and_intro;eapply transitive;[|apply ArithmeticTypedModelSyntax.syntax_cover| |apply ArithmeticTypedModelSyntax.syntax_cover].
 - apply(m(Le(syntax_bound P)W));unfold W;ArithmeticFusedZeroSelection.pick.
 - change (derives J(Le(room(rn f(normal_bound P)))(rn f W)));rewrite <-ArithmeticScopeCarrier.scope_limit_rename;apply(m(Le(room(normal_bound P))W));unfold W;ArithmeticFusedZeroSelection.pick. }
 pose proof(m _ M)as m0;rewrite conditions_rename in m0.
 eapply(go J f m).
 - exact(ArithmeticNeutralScopeInputs.typed_scope J P1 Q _ _ _ _ m0 mp space ltac:(take m ta ArithmeticTypedEnvironmentSyntax.typing_rename)).
 - exact(ArithmeticNeutralScopeInputs.typed_scope J P1 Q _ _ _ _ m0 mp space ltac:(take m tb ArithmeticTypedEnvironmentSyntax.typing_rename)).
Qed.
Definition offer G n k u cod L H ar h result:=forall K g ur br,mv G K g->wit K Shift[Zero;rn g u;ur]->
 wit K Substitute[Succ(rn g k);ur;rn g cod;br]->output K(rn g n)(rn g k)(rn g u)(rn g L)(rn g H)(rn g ar)br(rn g h)(rename_formula g result).
Theorem application G X n D k u f a L H o ar result(M:derives G(ready X))(origin:derives G(orig X(Succ n)D f a(pi L H)o))
 (cut:derives G(Le k n))(su:scope G n u)(arg:wit G Substitute[k;u;a;ar])(go:offer G n k u(o 1)L H ar(o 7)result):derives G result.
Proof.
 pose(source:=and_left _ _ _ (and_right _ _ _ origin));pose(Q:=obs X);pose(mq:=and_left _ _ _ M).
 eapply(slices G Q n D a(o 0)(o 1)(o 4)result mq ltac:(field source)ltac:(field source));intros J l prev sa sb.
 eapply(ArithmeticFusedSelectedResultInputs.codomain J(rn l n)(rn l k)(rn l u)(rn l(o 1))(rename_formula l result)(prev _ cut)(sm _ _ _ _ _ prev su)sb).
 intros K g ur br more shifted body;rewrite ArithmeticDomainSyntax.rename_formula_comp;pose(fg:=fun j=>g(l j));pose(merged:=join _ _ _ _ _ prev more).
 repeat rewrite rename_term_comp in shifted;repeat rewrite rename_term_comp in body.
 pose(rd:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ source))))))))).
 pose proof(merged _ rd)as moved;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in moved.
 assert(old:wit G Substitute[Zero;a;o 1;o 6])by(exists(syntax_bound Q),(syntax_table Q);split;[exact(original_model _ _ mq)|field source]).
 pose(ax:=sm _ _ _ _ _ more sa);cbn [rename_term] in ax;repeat rewrite rename_term_comp in ax.
 pose(bx:=sm _ _ _ _ _ more sb);cbn [rename_term] in bx;repeat rewrite rename_term_comp in bx.
 exact(ArithmeticFusedSelectedResultProduct.at_copies K(rename_parameters fg Q)(rn fg n)(rn fg k)(rn fg u)(rn fg a)(rn fg(o 1))(rn fg(o 6))
 ur(rn fg ar)br(rn fg(o 7))(rn fg L)(rn fg H)(rename_formula fg result)ltac:(take merged mq conditions_rename)(merged _ cut)(sm _ _ _ _ _ merged su)ax bx moved
 (wm _ _ _ _ _ merged old)shifted(wm _ _ _ _ _ merged arg)body(go K fg ur br merged shifted body)).
Qed.
End ArithmeticFusedSelectedResultSource.
Print Assumptions ArithmeticFusedSelectedResultSource.application.
