(** The two physical cuts in an applied dependent classifier commute.  The
    resulting term reaches the copy of the original result along a counted
    standard path, bounded by the original application's own read script. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStandardProgram ArithmeticStandardChainSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets
 ArithmeticFusedPathDeclarationReadCut ArithmeticFusedPathDeclarationSquare ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare
 ArithmeticSubstitutionInterchangeConstruction ArithmeticSubstitutionInterchangeModelBounds ArithmeticNeutralInterchangeSquare ArithmeticProjectedRawInput ArithmeticDevelopedApplicationInputs
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultTrace.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sm:=ArithmeticProjectedRawInput.scoped_up.
Local Abbreviation walk:=ArithmeticStandardProgram.fact. Local Abbreviation chain:=ArithmeticStandardChainSyntax.chain.
Local Abbreviation diag:=ArithmeticFusedPathDeclarationSquare.diagram.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in field v].
Local Ltac lift m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition trace G n arg cod total h target result:=forall K f A B C D R N H S j,mv G K f->
 wit K Substitute[Zero;rn f arg;rn f cod;rn f total]->derives K(chain A B C D R N H S)->
 derives K(Le j(rn f h))->derives K(walk D S(rn f n)(rn f total)j(rn f target))->derives K(rename_formula f result).
Definition interchanged G W R n k u a B s ar br ur total result (data:derives G(diag W R n k u a B s ar br ur total))
 (use:forall K f,mv G K f->wit K Substitute[Zero;rn f ar;rn f br;rn f total]->derives K(rename_formula f result)):derives G result.
Proof.
 eapply ex_elim;[exact(ArithmeticSubstitutionInterchangeConstruction.construct G W R n Zero k a u ur B s total br ar
 ltac:(field data)(zero _ _)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)
 ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data)ltac:(field data))|].
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G F);
 pose(q:=ArithmeticNeutralInterchangeSquare.moved_pair _ W(Var 0)(rn S ar)(rn S br)(rn S total)(and_right _ _ _ (here C F)))end.
 eapply(use _ S m);eexists;exists(Var 0);split;[exact(and_left _ _ _ q)|exact(and_right _ _ _ q)].
Qed.
Theorem at_diagram G Q W R n k u a B s ar br ur total h T target result (M:derives G(conditions Q))(rd:derives G(read Q(Succ n)s h T))
 (data:derives G(diag W R n k u a B s ar br ur total))(copy:wit G Substitute[k;u;T;target])(go:trace G n ar br total h target result):derives G result.
Proof.
 destruct copy as [I [V [mi applied]]].
 assert(su:sc G n u)by(exists W,R;split;field data).
 eapply(ArithmeticFusedPathDeclarationReadCut.named G Q n k u s h T W R I V total target result M ltac:(field data)rd su ltac:(field data)ltac:(field data)mi applied).
 intros J g A B0 C D R0 N H S0 i m paths fee path.
 eapply(interchanged J(rn g W)(rn g R)(rn g n)(rn g k)(rn g u)(rn g a)(rn g B)(rn g s)(rn g ar)(rn g br)(rn g ur)(rn g total)_ ltac:(lift m data ArithmeticFusedPathDeclarationSquare.diagram_ren)).
 intros K f more cross;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof(more _ fee)as bound;cbn [rename_formula] in bound;rewrite rename_term_comp in bound.
 pose proof(more _ path)as p;rewrite ArithmeticStandardProgram.fact_rename in p;repeat rewrite rename_term_comp in p.
 repeat rewrite rename_term_comp in cross.
 exact(go K _ _ _ _ _ _ _ _ _ (rn f i)(join _ _ _ _ _ m more)cross ltac:(lift more paths ArithmeticStandardChainSyntax.chain_rename)bound p).
Qed.
End ArithmeticFusedSelectedResultTrace.
Print Assumptions ArithmeticFusedSelectedResultTrace.at_diagram.
