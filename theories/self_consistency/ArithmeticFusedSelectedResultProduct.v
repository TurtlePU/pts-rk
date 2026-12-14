(** On a product result, the copied target of the original read has the
    two actual component substitutions.  Its domain and codomain share
    the same binder shift, and the physical argument stays fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticFusedPathDeclarationSquare ArithmeticFusedSelectedResultTrace
 ArithmeticSubstitutionNodeView ArithmeticSubstitutionBinaryConstructors ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticProjectedRawInput ArithmeticDevelopedApplicationInputs
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation pi:=(binary TPi). Local Abbreviation walk:=ArithmeticStandardProgram.fact. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sm:=ArithmeticProjectedRawInput.scoped_up.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in field v].
Local Ltac lift m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition product G k u L H target result (copy:wit G Substitute[k;u;pi L H;target])
 (go:forall J f v l h,mv G J f->derives J(Eq(rn f target)(pi l h))->
 wit J Shift[Zero;rn f u;v]->wit J Substitute[rn f k;rn f u;rn f L;l]->
 wit J Substitute[Succ(rn f k);v;rn f H;h]->derives J(rename_formula f result)):derives G result.
Proof.
 destruct copy as [W [R [mt raw]]];eapply(ArithmeticBoundedQuantifierBlocks.eliminate 3 W);[|exact(ArithmeticSubstitutionNodeView.node_view G ArithmeticBinaryConstructors.PiNode W R k u L H target mt raw)].
 unfold ArithmeticQuantifierBlocks.raise;match goal with |-derives (?F::?K) _=>pose(g:=fun i=>3+i);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W F);
 pose(info:=here K F);pose proof(m _ mt)as mm;rewrite model_rename in mm end.
 eapply(go _ g(Var 0)(Var 2)(Var 1)m);[exact(and_left _ _ _ info)| | |];exists(rn g W),(rn g R);split;[exact mm|field info|exact mm|field info|exact mm|field info].
Qed.
Definition output G n k u L H arg cod h result:=forall J f v l b total A B C D R N H0 S j,mv G J f->
 wit J Shift[Zero;rn f u;v]->wit J Substitute[rn f k;rn f u;rn f L;l]->
 wit J Substitute[Succ(rn f k);v;rn f H;b]->wit J Substitute[Zero;rn f arg;rn f cod;total]->
 derives J(chain A B C D R N H0 S)->derives J(Le j(rn f h))->derives J(walk D S(rn f n)total j(pi l b))->derives J(rename_formula f result).
Definition at_diagram G Q W R n k u a cod s ar br ur total h L H target result(M:derives G(conditions Q))
 (rd:derives G(read Q(Succ n)s h(pi L H)))(data:derives G(ArithmeticFusedPathDeclarationSquare.diagram W R n k u a cod s ar br ur total))
 (copy:wit G Substitute[k;u;pi L H;target])(go:output G n k u L H ar br h result):derives G result.
Proof.
 eapply(ArithmeticFusedSelectedResultTrace.at_diagram G Q W R n k u a cod s ar br ur total h(pi L H)target result M rd data copy).
 intros J f A B C D R0 N H0 S0 i m app0 p fee path;pose(src:=wm _ _ _ _ _ m copy);cbn [map] in src;rewrite ArithmeticBinaryConstructors.binary_rename in src.
 eapply(product J(rn f k)(rn f u)(rn f L)(rn f H)(rn f target)(rename_formula f result)src).
 intros K g v l b more eq0 sh left right;rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(merge:=join _ _ _ _ _ m more).
 pose proof(more _ path)as walk0;rewrite ArithmeticStandardProgram.fact_rename in walk0;repeat rewrite rename_term_comp in walk0.
 pose proof(more _ fee)as bb;cbn [rename_formula] in bb;rewrite rename_term_comp in bb.
 pose(app1:=wm _ _ _ _ _ more app0);cbn [map rename_term] in app1;repeat rewrite rename_term_comp in app1.
 repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right. cbn [rename_formula] in eq0;rewrite rename_term_comp in eq0.
 eapply(go K _ v l b(rn (fun j=>g(f j)) total)_ _ _ _ _ _ _ _(rn g i)merge sh left right app1 ltac:(lift more p ArithmeticStandardChainSyntax.chain_rename)bb).
 eapply ArithmeticFactTransport.transport;[|exact walk0];repeat first [split|apply eq_reflexivity|exact eq0|exact tt].
Qed.
Theorem at_copies G Q n k u a cod s ur ar br h L H result(M:derives G(conditions Q))(cut:derives G(Le k n))
 (su:sc G n u)(sa:sc G(Succ n)a)(sb:sc G(Succ(Succ n))cod)(rd:derives G(read Q(Succ n)s h(pi L H)))
 (old:wit G Substitute[Zero;a;cod;s])(shift:wit G Shift[Zero;u;ur])(arg:wit G Substitute[k;u;a;ar])(body:wit G Substitute[Succ k;ur;cod;br])
 (go:output G n k u L H ar br h result):derives G result.
Proof.
 eapply(ArithmeticDevelopedApplicationInputs.both G Q n k u s h(pi L H)result M cut su rd);intros J f total target m first second _.
 rewrite ArithmeticBinaryConstructors.binary_rename in second.
 eapply(ArithmeticFusedPathDeclarationSquareRows.collect J(rn f n)(rn f k)(rn f u)(rn f a)(rn f cod)(rn f s)(rn f ar)(rn f br)(rn f ur)total _
 (m _ cut)(sm _ _ _ _ _ m sb)(sm _ _ _ _ _ m sa)(sm _ _ _ _ _ m su)(wm _ _ _ _ _ m old)first(wm _ _ _ _ _ m shift)(wm _ _ _ _ _ m body)(wm _ _ _ _ _ m arg)).
 intros K g W R more data;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in data. pose(merged:=join _ _ _ _ _ m more);pose(fg:=fun j=>g(f j)).
 pose(cp:=wm _ _ _ _ _ more second);cbn [map] in cp;rewrite ArithmeticBinaryConstructors.binary_rename in cp;repeat rewrite rename_term_comp in cp.
 pose proof(merged _ rd)as rr;rewrite ArithmeticTypedSourcePackets.read_rename,ArithmeticBinaryConstructors.binary_rename in rr.
 eapply(at_diagram K(rename_parameters fg Q)W R(rn fg n)(rn fg k)(rn fg u)(rn fg a)(rn fg cod)(rn fg s)(rn fg ar)(rn fg br)(rn fg ur)(rn g total)(rn fg h)
 (rn fg L)(rn fg H)(rn g target)(rename_formula fg result)ltac:(lift merged M conditions_rename) rr data cp).
 intros E l v i b t W0 R0 C D S N H0 V j after sh left right raw chain0 pay run;rewrite ArithmeticDomainSyntax.rename_formula_comp.
   repeat rewrite rename_term_comp in sh;repeat rewrite rename_term_comp in left;repeat rewrite rename_term_comp in right;repeat rewrite rename_term_comp in raw;repeat rewrite rename_term_comp in run. rewrite rename_term_comp in pay.
   exact(go E _ v i b t W0 R0 C D S N H0 V j(join _ _ _ _ _ merged after)sh left right raw chain0 pay run).
Qed.
End ArithmeticFusedSelectedResultProduct.
Print Assumptions ArithmeticFusedSelectedResultProduct.at_copies.
