(** A compact hidden codomain read, together with the original reached
    application, gives its dependent classifier and typing in the fixed
    destination. The target's own readback is produced here. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticDiscreteOrder ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax ArithmeticCapturedBinderRows ArithmeticCapturedInnerReadCases ArithmeticProjectedRawInput
 ArithmeticParallelPassObservation ArithmeticNormalHistorySyntax ArithmeticTermTowerBounds ArithmeticFusedPathDeclarationApplicationSource
 ArithmeticFusedPathDeclarationRawPrice ArithmeticFusedPathDeclarationClassifierPrice ArithmeticFusedPathDeclarationSquarePrice ArithmeticFusedPathDeclarationSquareRows
 ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedPathDeclarationNeutralEndpoint ArithmeticFusedPathDeclarationNeutral ArithmeticSourceSubstitutionReadbackPrice
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicProductReturn ArithmeticNeutralScopeInputs
 ArithmeticNeutralClassifierReadback ArithmeticNeutralTraceReadback ArithmeticNeutralSquarePrice ArithmeticConstructedStandardReadbackSyntax ArithmeticModelCarrier
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax.
Module ArithmeticFusedPathDeclarationFunded.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation raw W R op xs:=(fact R(Succ W)op xs). Local Abbreviation line Q op xs:=(raw(syntax_bound Q)(syntax_table Q)op xs).
Local Abbreviation orig W R:=(model W R(Succ W)). Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation fr:=ArithmeticParallelPassObservation.frame.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation res Z:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)).
Local Abbreviation witness:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wmove:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation fields:=ArithmeticNeutralTraceReadback.fields. Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius. Local Abbreviation pk:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation paid:=ArithmeticNeutralSquarePrice.paid. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation src:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation ret:=ArithmeticCapturedInnerReadCases.result. Local Abbreviation neutral:=ArithmeticCapturedInnerReadCases.Neutral.
Local Abbreviation children:=ArithmeticFusedPathDeclarationNeutralEndpoint.children.
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Opaque iterate.
Definition paid_ren b v f:rename_formula f(paid b v)=paid(rn f b)(rn f v).
Proof. unfold paid;cbn [rename_formula];rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename,ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename;reflexivity. Qed.
Definition raised G v P (small:derives G(bp P v)):derives G(bp P(iterate 1150 v)).
Proof. apply and_intro;eapply transitive;[exact(and_left _ _ _ small)|apply increasing|exact(and_right _ _ _ small)|apply increasing]. Qed.
Definition use_raw G v Q Z PB n k u a B x ar br ur total nb hb na ha z bill R T
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(origT:derives G(orig(iterate 256 v)T))(origR:derives G(orig(iterate 153 v)R))
 (fund:derives G(radius v Z))(source_size:derives G(bp Q v))(hidden_size:derives G(bp PB(iterate 1150 v)))
 (cut:derives G(Le k n))(sn:derives G(Le(Succ n)v))(sb:sc G(Succ(Succ n))B)(sa:sc G(Succ n)a)(su:sc G n u)
 (old:derives G(line Q Substitute[Zero;a;B;x]))(arg:derives G(line Q Substitute[k;u;a;ar]))(next:derives G(raw(iterate 153 v)R Substitute[k;u;x;total]))
 (sh:witness G Shift[Zero;u;ur])(cod:witness G Substitute[Succ k;ur;B;br])
 (rb:derives G(read PB(Succ n)br hb nb))(ra:derives G(read Q n ar ha na))(rc:derives G(pk bill n total z))(rcsize:derives G(paid bill(iterate 1100 v))):
 derives G(res Z n na nb z).
Proof.
 pose(mr:=original_model _ _ mq). pose(qv:=and_left _ _ _ source_size).
 assert(qs:derives G(Le(syntax_bound Q)(iterate 256 v)))by(eapply transitive;[exact qv|apply increasing]).
 assert(bb:derives G(Le B v))by(eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Substitute[Zero;a;B;x]2 old)|exact qv]).
 assert(aa:derives G(Le a v))by(eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Substitute[Zero;a;B;x]1 old)|exact qv]).
 assert(uu:derives G(Le u v))by(eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact(field_bound _ _ _ Substitute[k;u;a;ar]1 arg)|exact qv]).
 eapply(ArithmeticFusedPathDeclarationSquarePrice.fixed G v Z PB Q T n k u a B x ar br ur total nb hb na ha z bill mz mb mq);[|exact rb|exact ra|exact rc|exact fund|exact hidden_size|exact(raised _ _ _ source_size)|exact rcsize].
 eapply(ArithmeticFusedPathDeclarationRawPrice.table G v T n k u a B x ar br ur total origT cut sn bb aa uu sb sa su);
 [exact(ArithmeticFusedPathDeclarationRawPrice.origin _ _ _ _ _ _ _ mr qs origT old)|
 eapply ArithmeticFusedPathDeclarationRawPrice.origin;[exact origR|apply height_monotone;lia|exact origT|exact next]|exact sh|exact cod|exact(ArithmeticFusedPathDeclarationRawPrice.origin _ _ _ _ _ _ _ mr qs origT arg)].
Qed.
Definition receipt G Q Z PB q v n k u a B x h T rawT scriptT z r L ar na ha br nb hb ur
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(fq:derives G(fr q))
 (fund:derives G(radius v Z))(qv:derives G(bp Q v))(bv:derives G(bp PB(iterate 1150 v)))(ff:derives G(fields q r v))(cut:derives G(Le k n))
 (sb:sc G(Succ(Succ n))B)(sa:sc G(Succ n)a)(su:sc G n u)
 (old:derives G(line Q Substitute[Zero;a;B;x]))(rd:derives G(read Q(Succ n)x h T))(op:derives G(row Q n k u T rawT scriptT z))(walk:derives G(hist(q 0)(q 5)n rawT z r L))(nz:derives G(nf Z n z))
 (arg:derives G(line Q Substitute[k;u;a;ar]))(ra:derives G(read Q n ar ha na))(sh:witness G Shift[Zero;u;ur])(cod:witness G Substitute[Succ k;ur;B;br])(rb:derives G(read PB(Succ n)br hb nb)):
 derives G(res Z n na nb z).
Proof.
 pose(sn:=transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 0 rd)(and_right _ _ _ qv)).
 eapply(ArithmeticFusedPathDeclarationClassifierPrice.actual G Q Z q v n k u x h T rawT scriptT z r L _ mq mz fq(and_left _ _ _ qv)(and_right _ _ _ qv)ff cut su rd op walk nz).
 intros J f R total b m mr ss pack small. eapply(ArithmeticProjectedRawInput.fresh J(iterate 256(rn f v)));intros K g U m1 mu.
 rewrite iterate_rename,rename_term_comp in mu;rewrite ArithmeticDomainSyntax.rename_formula_comp,ArithmeticNeutralClassifierReadback.receipt_ren.
 pose(mg:=join _ _ _ _ _ m m1). pose(l:=fun i=>g(f i)).
 eapply(use_raw K(rn l v)(rename_parameters l Q)(rename_parameters l Z)(rename_parameters l PB)(rn l n)(rn l k)(rn l u)(rn l a)(rn l B)(rn l x)(rn l ar)(rn l br)(rn l ur)(rn g total)(rn l nb)(rn l hb)(rn l na)(rn l ha)(rn l z)(rn g b)(rn g R)U).
 - take mg mq conditions_rename.
 - take mg mz conditions_rename.
 - take mg mb conditions_rename.
 - exact mu.
 - pose proof(m1 _ mr)as p;rewrite model_rename in p;cbn [rename_term]in p;rewrite iterate_rename,rename_term_comp in p;exact p.
 - take mg fund ArithmeticFusedPathDeclarationSquarePrice.radius_ren.
 - take mg qv ArithmeticFusedPathDeclarationSquarePrice.bounds_ren.
 - pose proof(mg _ bv)as p;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in p;exact p.
 - exact(mg _ cut).
 - exact(mg _ sn).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mg sb).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mg sa).
 - exact(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ mg su).
 - take mg old fact_rename.
 - take mg arg fact_rename.
 - pose proof(m1 _ ss)as p;rewrite fact_rename in p;cbn [map rename_term]in p;rewrite iterate_rename,!rename_term_comp in p;exact p.
 - exact(wmove _ _ _ _ _ mg sh).
 - exact(wmove _ _ _ _ _ mg cod).
 - take mg rb ArithmeticTypedSourcePackets.read_rename.
 - take mg ra ArithmeticTypedSourcePackets.read_rename.
 - pose proof(m1 _ pack)as p;rewrite ArithmeticConstructedStandardReadbackSyntax.package_rename,!rename_term_comp in p;exact p.
 - pose proof(m1 _ small)as p;rewrite paid_ren,iterate_rename,rename_term_comp in p;exact p.
Qed.
Theorem application G Q Z PB p q (s:nat->term)v D j f a A B c cv d dv x h ha fr0 ar w br nb hb ur na
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(incl:derives G(inc Q Z))(fund:derives G(pay Q Z))(fq:derives G(fr q))
 (dest:derives G(radius v Z))(qv:derives G(bp Q v))(bv:derives G(bp PB(iterate 1150 v)))(ff:derives G(fields q(s 12)v))
 (data:derives G(st Q p q s))(window:derives G(win(normal_bound Q)(s 1)D))(cut:derives G(Le(s 2)(s 0)))(su:sc G(s 0)(s 3))
 (parts:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)A B c cv d dv x h ha))
 (rawa:derives G(line Q Substitute[s 2;s 3;a;ar]))(seen:derives G(ret neutral Q(s 0)fr0 ar(s 7)(s 8)w))
 (shift:witness G Shift[Zero;s 3;ur])(cod:witness G Substitute[Succ(s 2);ur;B;br])(rb:derives G(read PB(Succ(s 0))br hb nb))
 (typed:derives G(children Z(s 0)D(w 3)(w 4)na nb(s 11)c d)):derives G(ty Z(s 0)D(s 8)(s 11)).
Proof.
 eapply(ArithmeticFusedPathDeclarationNeutralEndpoint.regular G Q Z p q s D j f a A B c cv d dv x h ha fr0 ar w nb na mq mz incl fund data window parts seen typed).
 pose(a0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ parts)))).
 pose(b0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 pose(room:=ArithmeticFusedPathDeclarationNeutral.scope_room G Q Z incl fund).
 pose(observed:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose(r0:=and_left _ _ _ observed). pose(nz:=ArithmeticFusedSymbolicProductReturn.normal _ _ _ _ _ _ _ _ _ _ mq mz incl fund r0).
 eapply(receipt G Q Z PB q v(s 0)(s 2)(s 3)a B x h(s 5)(s 9)(s 10)(s 11)(s 12)(s 14)ar(w 4)(w 1)br nb hb ur);
 [exact mq|exact mz|exact mb|exact fq|exact dest|exact qv|exact bv|exact ff|exact cut|exact(ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mz room b0)|
 exact(ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mz room a0)|exact su|field parts|field parts|exact r0|exact(and_right _ _ _ observed)|exact nz|exact rawa|field seen|exact shift|exact cod|exact rb].
Qed.
End ArithmeticFusedPathDeclarationFunded.
Print Assumptions ArithmeticFusedPathDeclarationFunded.application.
