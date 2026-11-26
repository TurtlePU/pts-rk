(** Eliminate the neutral application branch at a reached source site.
    First derive its dependent classifier in a common observer. In a fixed
    observer an independently successful target classifier reading suffices,
    with its value identified from the two original paths. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicLambdaReturn ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicProductReturn ArithmeticCapturedInnerReadCases
 ArithmeticFusedPathDeclarationApplicationSource ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedPathDeclarationNeutralEndpoint ArithmeticFusedPathDeclarationSquareRows
 ArithmeticNeutralClassifierReadback ArithmeticDevelopedReadbackAgreement ArithmeticNeutralScopeInputs ArithmeticScopeCarrier ArithmeticProjectedRawInput ArithmeticFusedZeroBinderPrice
 ArithmeticTermTowerBounds ArithmeticParallelPassObservation ArithmeticFactTransport ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax
 ArithmeticCapturedBetaEndpoint ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticNormalizedProgram.
Module ArithmeticFusedPathDeclarationNeutral.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation pay:=ArithmeticFusedSymbolicLambdaReturn.price. Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window.
Local Abbreviation src:=ArithmeticFusedPathDeclarationApplicationSource.fields. Local Abbreviation ret:=ArithmeticCapturedInnerReadCases.result. Local Abbreviation neutral:=ArithmeticCapturedInnerReadCases.Neutral.
Local Abbreviation witness:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation children:=ArithmeticFusedPathDeclarationNeutralEndpoint.children. Local Abbreviation ext:=(binary GExtend). Local Abbreviation srt:=(unary TSort).
Local Abbreviation raw Q op xs:=(fact(syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation res Z:=(ArithmeticNeutralClassifierReadback.receipt(syntax_bound Z)(syntax_table Z)(normal_bound Z)(normal_table Z)).
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h) in field a].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Definition scope_room G Q Z (incl:derives G(inc Q Z))(fund:derives G(pay Q Z)):derives G(And(Le(syntax_bound Q)(syntax_bound Z))(Le(ArithmeticScopeCarrier.scope_limit(normal_bound Q))(syntax_bound Z))).
Proof.
 apply and_intro;[field incl|]. pose(n:=normal_bound Q).
 eapply transitive;[apply (ArithmeticFusedZeroBinderPrice.one _ _ ArithmeticScopeCarrier.scope_limit_subst eq_refl G n n);apply reflexive|].
 eapply transitive;[|exact(and_left _ _ _ fund)]. unfold ArithmeticFusedSymbolicTargetWindow.radius;rewrite <-ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Definition read_site G Q Z PB p q (s:nat->term)j f a A B c cv d dv x h ha fr ar v br nb hb ur X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(incl:derives G(inc Q Z))(fund:derives G(pay Q Z))(fq:derives G(frame q))
 (data:derives G(st Q p q s))(cut:derives G(Le(s 2)(s 0)))(su:sc G(s 0)(s 3))
 (parts:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)A B c cv d dv x h ha))
 (rawa:derives G(raw Q Substitute[s 2;s 3;a;ar]))(seen:derives G(ret neutral Q(s 0)fr ar(s 7)(s 8)v))
 (shift:witness G Shift[Zero;s 3;ur])(cod:witness G Substitute[Succ(s 2);ur;B;br])(rb:derives G(read PB(Succ(s 0))br hb nb))
 (go:forall J g Y,mv G J g->derives J(conditions Y)->derives J(res Y(rn g(s 0))(rn g(v 4))(rn g nb)(rn g(s 11)))->derives J(rename_formula g X)):derives G X.
Proof.
 pose(a0:=and_left _ _ _ (and_left _ _ _ (and_left _ _ _ (and_right _ _ _ parts)))).
 pose(b0:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ parts))))).
 pose(room:=scope_room G Q Z incl fund). pose(receipt:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data)))).
 pose(r0:=and_left _ _ _ receipt).
 pose(nz:=ArithmeticFusedSymbolicProductReturn.normal _ _ _ _ _ _ _ _ _ _ mq mz incl fund r0).
 eapply(ArithmeticFusedPathDeclarationNeutralSquare.at_read G Q Z PB q j(s 0)(s 1)(s 2)(s 3)f a(s 5)A B c cv d dv x h ha(s 9)(s 10)(s 11)(s 12)(s 14)fr ar(s 7)(s 8)v br nb hb ur X);
 [exact mq|exact mz|exact mb|exact fq|exact cut|exact(ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mz room b0)|
 exact(ArithmeticNeutralScopeInputs.typed_scope _ _ _ _ _ _ _ mq mz room a0)|exact su|exact parts|exact r0|exact(and_right _ _ _ receipt)|exact nz|exact rawa|exact seen|exact shift|exact cod|exact rb|exact go].
Qed.
Definition raise_receipt G P Q n a b z (incl:derives G(inc P Q))(got:derives G(res P n a b z)):derives G(res Q n a b z).
Proof.
 eapply ArithmeticNeutralClassifierReadback.open_receipt;[exact got|];intros J f x h m sub rd.
 pose proof(m _ incl)as i;rewrite ArithmeticTypedSourceTransfer.includes_rename in i. rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply ArithmeticNeutralClassifierReadback.close;[exact (ArithmeticTypedSourceTransfer.numeric _ _ _ Substitute _ i sub)|exact (ArithmeticTypedSourceTransfer.auxiliary _ _ _ ArithmeticNormalizedProgram.ReadN _ i rd)].
Qed.
Definition room_up G Q Z Y (old:derives G(pay Q Z))(inc0:derives G(inc Z Y)):derives G(pay Q Y).
Proof. apply and_intro;[eapply transitive;[exact(and_left _ _ _ old)|field inc0]|eapply transitive;[exact(and_right _ _ _ old)|field inc0]]. Qed.
Definition includes_compose G Q Z Y (one:derives G(inc Q Z))(two:derives G(inc Z Y)):derives G(inc Q Y).
Proof. apply and_intro;[field one|apply and_intro;[field (and_right _ _ _ two)|apply and_intro;eapply transitive;[field one|field two|field one|field two]]]. Qed.
Definition obs_ren n Q f a h z v g:rename_formula g(ret neutral Q n f a h z v)=
 ret neutral(rename_parameters g Q)(rn g n)(rn g f)(rn g a)(rn g h)(rn g z)(ren g v).
Proof. cbn [ret ArithmeticCapturedInnerReadCases.result rename_formula];rewrite !ArithmeticTypedSourcePackets.read_rename,!ArithmeticBinaryConstructors.binary_rename,!ArithmeticArgumentPruning.unary_rename.
 unfold ArithmeticCapturedApplicationRead.ArithmeticCapturedApplicationRead.wrap;rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Definition with_receipt G Q Z Y p q (s:nat->term)D j f a A B c cv d dv x h ha fr ar v nb na X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(my:derives G(conditions Y))(incl:derives G(inc Q Z))(room:derives G(pay Q Z))
 (data:derives G(st Q p q s))(window:derives G(win(normal_bound Q)(s 1)D))(source:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)A B c cv d dv x h ha))
 (seen:derives G(ret neutral Q(s 0)fr ar(s 7)(s 8)v))(formed:derives G(children Z(s 0)D(v 3)(v 4)na nb(s 11)c d))(got:derives G(res Y(s 0)(v 4)nb(s 11)))
 (go:forall J g W,mv G J g->derives J(conditions W)->derives J(inc(rename_parameters g Z)W)->derives J(ty W(rn g(s 0))(rn g D)(rn g(s 8))(rn g(s 11)))->derives J(rename_formula g X)):derives G X.
Proof.
 eapply(ArithmeticDevelopedReadbackAgreement.together G Z Y Zero X mz my);intros J g W m mw iz iy _.
 pose proof(m _ mq)as mm;rewrite conditions_rename in mm. pose proof(m _ incl)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(m _ room)as fd;rewrite ArithmeticFusedSymbolicLambdaReturn.price_ren in fd.
 pose proof(m _ formed)as ff;rewrite ArithmeticFusedPathDeclarationNeutralEndpoint.children_ren in ff.
 pose proof(m _ got)as rr;rewrite ArithmeticNeutralClassifierReadback.receipt_ren in rr.
 apply(go J g W m mw iz).
 eapply(ArithmeticFusedPathDeclarationNeutralEndpoint.regular J(rename_parameters g Q)W(ren g p)(ren g q)(ren g s)(rn g D)(rn g j)(rn g f)(rn g a)(rn g A)(rn g B)(rn g c)(rn g cv)(rn g d)(rn g dv)(rn g x)(rn g h)(rn g ha)(rn g fr)(rn g ar)(ren g v)(rn g nb)(rn g na));
 [exact mm|exact mw|exact(includes_compose _ _ _ _ ii iz)|exact(room_up _ _ _ _ fd iz)|take m data ArithmeticFusedSymbolicSite.state_ren|take m window ArithmeticFusedSymbolicTargetWindow.window_ren|
 take m source ArithmeticFusedPathDeclarationApplicationSource.fields_ren|take m seen obs_ren|exact(ArithmeticFusedPathDeclarationNeutralEndpoint.transfer _ _ _ _ _ _ _ _ _ _ _ _ iz ff)|exact(raise_receipt _ _ _ _ _ _ _ iy rr)].
Qed.
Definition strict G Q Z PB p q (s:nat->term)D j f a A B c cv d dv x h ha fr ar v br nb hb ur na X
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(incl:derives G(inc Q Z))(fund:derives G(pay Q Z))(fq:derives G(frame q))
 (data:derives G(st Q p q s))(window:derives G(win(normal_bound Q)(s 1)D))(cut:derives G(Le(s 2)(s 0)))(su:sc G(s 0)(s 3))
 (parts:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)A B c cv d dv x h ha))
 (rawa:derives G(raw Q Substitute[s 2;s 3;a;ar]))(seen:derives G(ret neutral Q(s 0)fr ar(s 7)(s 8)v))
 (shift:witness G Shift[Zero;s 3;ur])(cod:witness G Substitute[Succ(s 2);ur;B;br])(rb:derives G(read PB(Succ(s 0))br hb nb))
 (typed:derives G(children Z(s 0)D(v 3)(v 4)na nb(s 11)c d))
 (go:forall J g W,mv G J g->derives J(conditions W)->derives J(inc(rename_parameters g Z)W)->derives J(ty W(rn g(s 0))(rn g D)(rn g(s 8))(rn g(s 11)))->derives J(rename_formula g X)):derives G X.
Proof.
 eapply(read_site G Q Z PB p q s j f a A B c cv d dv x h ha fr ar v br nb hb ur X mq mz mb incl fund fq data cut su parts rawa seen shift cod rb).
 intros J l Y m my receipt.
 eapply(with_receipt J(rename_parameters l Q)(rename_parameters l Z)Y(ren l p)(ren l q)(ren l s)(rn l D)(rn l j)(rn l f)(rn l a)(rn l A)(rn l B)(rn l c)(rn l cv)(rn l d)(rn l dv)(rn l x)(rn l h)(rn l ha)(rn l fr)(rn l ar)(ren l v)(rn l nb)(rn l na));
 [take m mq conditions_rename|take m mz conditions_rename|exact my|take m incl ArithmeticTypedSourceTransfer.includes_rename|take m fund ArithmeticFusedSymbolicLambdaReturn.price_ren|
 take m data ArithmeticFusedSymbolicSite.state_ren|take m window ArithmeticFusedSymbolicTargetWindow.window_ren|take m parts ArithmeticFusedPathDeclarationApplicationSource.fields_ren|
 take m seen obs_ren|take m typed ArithmeticFusedPathDeclarationNeutralEndpoint.children_ren|exact receipt|].
 intros K g W m1 mw coverage judgment;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 rewrite ArithmeticCapturedBetaEndpoint.model_comp in coverage;unfold ren,ArithmeticParallelPassObservation.ren in judgment;repeat rewrite rename_term_comp in judgment.
 exact(go K _ W(ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1)mw coverage judgment).
Qed.
Theorem fixed G Q Z PB p q (s:nat->term)D j f a A B c cv d dv x h ha fr ar v br nb hb ur na candidate
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mb:derives G(conditions PB))(incl:derives G(inc Q Z))(fund:derives G(pay Q Z))(fq:derives G(frame q))
 (data:derives G(st Q p q s))(window:derives G(win(normal_bound Q)(s 1)D))(cut:derives G(Le(s 2)(s 0)))(su:sc G(s 0)(s 3))
 (parts:derives G(src Q j(Succ(s 0))(s 1)f a(s 5)A B c cv d dv x h ha))
 (rawa:derives G(raw Q Substitute[s 2;s 3;a;ar]))(seen:derives G(ret neutral Q(s 0)fr ar(s 7)(s 8)v))
 (shift:witness G Shift[Zero;s 3;ur])(cod:witness G Substitute[Succ(s 2);ur;B;br])(rb:derives G(read PB(Succ(s 0))br hb nb))
 (typed:derives G(children Z(s 0)D(v 3)(v 4)na nb(s 11)c d))(probe:derives G(res Z(s 0)(v 4)nb candidate)):
 derives G(ty Z(s 0)D(s 8)(s 11)).
Proof.
 eapply(ArithmeticFusedPathDeclarationNeutralEndpoint.regular G Q Z p q s D j f a A B c cv d dv x h ha fr ar v nb na mq mz incl fund data window parts seen typed).
 eapply(read_site G Q Z PB p q s j f a A B c cv d dv x h ha fr ar v br nb hb ur _ mq mz mb incl fund fq data cut su parts rawa seen shift cod rb).
 intros J g Y m my got;rewrite ArithmeticNeutralClassifierReadback.receipt_ren.
 eapply(ArithmeticFusedPathDeclarationNeutralEndpoint.identify J Y(rename_parameters g Z)(rn g(s 0))(rn g(v 4))(rn g nb)(rn g(s 11))(rn g candidate));
 [exact my|take m mz conditions_rename|exact got|take m probe ArithmeticNeutralClassifierReadback.receipt_ren].
Qed.
End ArithmeticFusedPathDeclarationNeutral.
Print Assumptions ArithmeticFusedPathDeclarationNeutral.read_site.
Print Assumptions ArithmeticFusedPathDeclarationNeutral.with_receipt.
Print Assumptions ArithmeticFusedPathDeclarationNeutral.strict.
Print Assumptions ArithmeticFusedPathDeclarationNeutral.fixed.
