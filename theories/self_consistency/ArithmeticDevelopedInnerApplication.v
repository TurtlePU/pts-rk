(** In an application-headed operator, a non-lambda internal argument
    suffices even when the outer replacement is a lambda. Recover both
    components of the operator's hidden product from its original rule. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticDevelopedApplicationHead ArithmeticDevelopedAtomicContractum ArithmeticScopeCarrier ArithmeticProjectedRawInput
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticCapturedBinderRows ArithmeticBinaryConstructors ArithmeticDomainSyntax ArithmeticCapturedBetaEndpoint.
Module ArithmeticDevelopedInnerApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation fields:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness.
Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove. Local Abbreviation pi:=(binary TPi).
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition result G n k u T X:=forall J f K raw h value,mv G J f->derives J(conditions K)->derives J(row K(rn f n)(rn f k)(rn f u)(rn f T)raw h value)->derives J(rename_formula f X).
Definition at_source G Q P PA PB j n D g a T A B c cv d dv x h p k u ur ar br ha hb na nb X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(ma:derives G(conditions PA))(mb:derives G(conditions PB))
 (room:derives G(And(Le(syntax_bound Q)(syntax_bound P))(Le(ArithmeticScopeCarrier.scope_limit(normal_bound Q))(syntax_bound P))))
 (cut:derives G(Le k n))(su:sc G n u)(typing:derives G(fields Q j(Succ n)D g a T A B c cv d dv x h p))
 (shift:wit G Shift[Zero;u;ur])(arg:derives G(row PA n k u a ar ha na))(cod:derives G(row PB(Succ n)(Succ k)ur B br hb nb))
 (neutral:derives G(Not(lam na)))(go:result G n k u T X):derives G X.
Proof.
 eapply(ArithmeticDevelopedAtomicContractum.from_reads G PA PB n ar br ha hb na nb X ma mb(and_right _ _ _ arg)(and_right _ _ _ cod)neutral).
 intros J f Z q value m mz fq norm walk.
 pose proof(m _ room)as size;cbn [rename_formula]in size;rewrite ArithmeticScopeCarrier.scope_limit_rename in size.
 eapply(ArithmeticDevelopedApplicationHead.at_source J(rename_parameters f Q)(rename_parameters f P)(rename_parameters f PA)(rename_parameters f PB)Z q
 (rn f j)(rn f n)(rn f D)(rn f g)(rn f a)(rn f T)(rn f A)(rn f B)(rn f c)(rn f cv)(rn f d)(rn f dv)(rn f x)(rn f h)(rn f p)(rn f k)(rn f u)(rn f ur)
 (rn f ar)(rn f br)(rn f ha)(rn f hb)(rn f na)(rn f nb)value Zero value _ ltac:(lift m mq conditions_rename)ltac:(lift m mp conditions_rename)
 ltac:(lift m ma conditions_rename)ltac:(lift m mb conditions_rename)mz fq size(m _ cut)(smove _ _ _ _ _ m su)ltac:(lift m typing ArithmeticFusedPathDeclarationApplicationSource.fields_ren)
 (wm _ _ _ _ _ m shift)ltac:(lift m arg ArithmeticCapturedBinderRows.row_ren)ltac:(lift m cod ArithmeticCapturedBinderRows.row_ren)norm walk).
 intros L x0 K y e more mk rd;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in rd.
 exact(go L _ K y e(rn x0 value)(join _ _ _ _ _ m more)mk rd).
Qed.
Theorem product G Q P PA PB j n D g a U V A B c cv d dv x h p k u ur ar br ha hb na nb X
 (mq:derives G(conditions Q))(mp:derives G(conditions P))(ma:derives G(conditions PA))(mb:derives G(conditions PB))
 (room:derives G(And(Le(syntax_bound Q)(syntax_bound P))(Le(ArithmeticScopeCarrier.scope_limit(normal_bound Q))(syntax_bound P))))
 (cut:derives G(Le k n))(su:sc G n u)(typing:derives G(fields Q j(Succ n)D g a(pi U V)A B c cv d dv x h p))
 (shift:wit G Shift[Zero;u;ur])(arg:derives G(row PA n k u a ar ha na))(cod:derives G(row PB(Succ n)(Succ k)ur B br hb nb))(neutral:derives G(Not(lam na)))
 (go:forall J f K ux Ux Vx du dv0 un vn,mv G J f->derives J(conditions K)->
 derives J(fact(syntax_table K)(Succ(syntax_bound K))Shift[Zero;rn f u;ux])->
 derives J(row K(rn f n)(rn f k)(rn f u)(rn f U)Ux du un)->derives J(row K(Succ(rn f n))(Succ(rn f k))ux(rn f V)Vx dv0 vn)->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(at_source G Q P PA PB j n D g a(pi U V)A B c cv d dv x h p k u ur ar br ha hb na nb X mq mp ma mb room cut su typing shift arg cod neutral).
 intros J f K y e value m mk rd;rewrite ArithmeticBinaryConstructors.binary_rename in rd.
 eapply(ArithmeticCapturedBinderRows.project J K false(rn f n)(rn f k)(rn f u)(pi(rn f U)(rn f V))(rn f U)(rn f V)y e value _ mk(eq_reflexivity _ _)rd).
 intros L w ux Ux Vx du dv0 un vn more _ _ _ sh r1 r2;rewrite ArithmeticDomainSyntax.rename_formula_comp;cbn [rename_term]in r2.
 repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in r1;repeat rewrite rename_term_comp in r2.
 exact(go L _ (rename_parameters w K)ux Ux Vx du dv0 un vn(join _ _ _ _ _ m more)ltac:(lift more mk conditions_rename)sh r1 r2).
Qed.
End ArithmeticDevelopedInnerApplication.
Print Assumptions ArithmeticDevelopedInnerApplication.product.
