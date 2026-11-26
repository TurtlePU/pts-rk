(** Install a priced ReadN and the original nonzero-cutoff substitution in
    one fixed checker. The same checker can hold all hidden product rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax
 ArithmeticTypedModelSyntax ArithmeticSourceModelWitnesses ArithmeticTermTowerBounds ArithmeticConstructedStandardReadbackSyntax ArithmeticNeutralSquarePrice
 ArithmeticModelCarrier ArithmeticRelativeModelCarrier ArithmeticCapturedBinderRows ArithmeticTypedSourcePackets ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticProjectedRawInput ArithmeticDevelopedProjectedHistory ArithmeticProjectedSweepWindow.
Module ArithmeticDevelopedCompactPackage.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation it:=iterate.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation pkg:=ArithmeticConstructedStandardReadbackSyntax.package.
Local Abbreviation pay:=ArithmeticNeutralSquarePrice.paid. Local Abbreviation small:=ArithmeticFusedPathDeclarationSquarePrice.bounds.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound. Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation src:=ArithmeticProjectedSweepWindow.source. Local Abbreviation dst:=ArithmeticProjectedSweepWindow.end_value. Local Abbreviation paid:=ArithmeticProjectedSweepWindow.paid.
Local Abbreviation val:=ArithmeticProjectedRawInput.value. Local Opaque iterate.
Definition funded v K:=And(Le(it 850 v)(syntax_bound K))(Le(it 850 v)(normal_bound K)).
Lemma funded_ren v K f:rename_formula f(funded v K)=funded(rn f v)(rename_parameters f K).
Proof. unfold funded;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Definition allocate G v X (go:forall J f K,mv G J f->derives J(conditions K)->derives J(small K(it 1106(rn f v)))->derives J(funded(rn f v)K)->derives J(rename_formula f X)):derives G X.
Proof.
 eapply(ArithmeticSourceModelWitnesses.with_model G(it 850 v));intros J f R N H S m _ _ _ _ model0;rewrite iterate_rename in model0.
 pose(P:=ArithmeticTypedModelSyntax.instance(it 850(rn f v))R N H S).
 pose(upper:=ArithmeticSourceModelWitnesses.carriers J(it 850(rn f v))(it 850(rn f v))(reflexive _ _));rewrite <-iterate_add in upper.
 eapply(go J f P m model0 upper);apply and_intro;[apply ArithmeticTypedModelSyntax.syntax_cover|apply ArithmeticTypedModelSyntax.normal_cover].
Qed.
Definition offer G K n k u t y z X:=forall J f d,mv G J f->derives J(row(rename_parameters f K)(rn f n)(rn f k)(rn f u)(rn f t)(rn f y)d(rn f z))->derives J(rename_formula f X).
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Theorem install G K W R B price0 n k u t y z X (mk:derives G(conditions K))(mw:derives G(model W R(Succ W)))(sw:derives G(Le W(syntax_bound K)))
 (sub:derives G(fact R(Succ W)Substitute[k;u;t;y]))(pack:derives G(pkg price0 n y z))(cost:derives G(pay price0 B))
 (sy:derives G(Le B(syntax_bound K)))(nr:derives G(Le B(normal_bound K)))(go:offer G K n k u t y z X):derives G X.
Proof.
 pose(raw:=ArithmeticModelCarrier.original_fact G W(syntax_bound K)R(syntax_table K)Substitute _ sw mw(original_model _ _ mk)sub).
 pose(ss:=transitive _ _ _ _ (and_left _ _ _ cost)sy). pose(nn:=transitive _ _ _ _ (and_right _ _ _ cost)nr).
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact pack];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?L) _=>pose(f:=fun j=>3+j);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G(ArithmeticConstructedStandardReadbackSyntax.storage price0)A);pose(data:=here L A)end.
 pose(P:=rename_parameters f K). pose proof(m _ mk)as mp;rewrite conditions_rename in mp.
 pose proof(m _ ss)as sy0;cbn [rename_formula] in sy0;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in sy0.
 pose proof(m _ nn)as nr0;cbn [rename_formula] in nr0;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in nr0.
 eapply(go _ f(Var 0)m);apply and_intro.
 - pose proof(m _ raw)as r;rewrite fact_rename in r;exact r.
 - eapply(ArithmeticRelativeModelCarrier.two_model_fact _ (nx(rn f price0))(normal_bound P)(sx(rn f price0))(syntax_bound P)(Var 2)(syntax_table P)(Var 1)(normal_table P)ArithmeticNormalizedProgram.ReadN _);
   first [exact nr0|exact sy0|exact(original_model _ _ mp)|exact(normal_model _ _ mp)|field data].
Qed.
Theorem from_source G e mid len v K n k u t y z b X (w:paid G e mid len v)(raw:val G(src mid)n k u t y)
 (mk:derives G(conditions K))(room:derives G(funded v K))(pack:derives G(pkg b n y z))(fee:derives G(pay b(it 850 v)))(go:offer G K n k u t y z X):derives G X.
Proof.
 pose(first:=ArithmeticDevelopedProjectedHistory.window_bound _ _ _ _ _ w).
 assert(base:derives G(Le(src mid)(dst v))).
 {eapply transitive;[unfold src,ArithmeticProjectedSweepWindow.start_value;apply(height_monotone 256 432);lia|exact first]. }
 assert(bound:derives G(Le(it 153(src mid))(syntax_bound K))).
 {eapply transitive;[apply monotone;exact base|unfold dst;rewrite <-iterate_add;eapply transitive;[apply(height_monotone _ 850);lia|exact(and_left _ _ _ room)]]. }
 eapply(install G K _ _ (it 850 v)b n k u t y z X mk (ArithmeticProjectedRawInput.original _ _ _ _ _ _ _ raw)bound
 (ArithmeticProjectedRawInput.raw_value _ _ _ _ _ _ _ raw)pack fee(and_left _ _ _ room)(and_right _ _ _ room)go).
Qed.
End ArithmeticDevelopedCompactPackage.
Print Assumptions ArithmeticDevelopedCompactPackage.allocate.
Print Assumptions ArithmeticDevelopedCompactPackage.from_source.
