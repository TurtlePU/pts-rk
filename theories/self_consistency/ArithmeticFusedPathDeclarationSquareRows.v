(** Collect the actual source and child Substitutes in one original table
    for the dependent application square. Scope and operation observers
    may all have different bounds. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticModelCarrier ArithmeticProjectedRawInput ArithmeticFusedZeroSelection
 ArithmeticSourceModelWitnesses ArithmeticFusedPathDeclarationSquare.
Module ArithmeticFusedPathDeclarationSquareRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation orig W R:=(model W R(Succ W)). Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation sum:=ArithmeticFusedZeroSelection.sum.
Definition witness G op xs:Type:={W:term & {R:term & (derives G(orig W R)*derives G(row W R op xs))%type}}.
Definition place G W R V op xs J f S (m:mv G J f)(mw:derives G(orig W R))(d:derives G(Le W V))(old:derives G(row W R op xs))(ms:derives J(orig(rn f V)S)):
 derives J(row(rn f V)S op(map(rn f)xs)).
Proof. pose proof(m _ mw)as mm;rewrite model_rename in mm. pose proof(m _ old)as rr;rewrite fact_rename in rr.
 exact(ArithmeticModelCarrier.original_fact J(rn f W)(rn f V)(rn f R)S op(map(rn f)xs)(m _ d)mm ms rr). Qed.
Theorem collect G n k u a B s ar br ur total X (depth:derives G(Le k n))(sb:sc G(Succ(Succ n))B)(sa:sc G(Succ n)a)(su:sc G n u)
 (old:witness G Substitute[Zero;a;B;s])(next:witness G Substitute[k;u;s;total])(shift:witness G Shift[Zero;u;ur])
 (cod:witness G Substitute[Succ k;ur;B;br])(arg:witness G Substitute[k;u;a;ar])
 (go:forall J f W R,mv G J f->derives J(ArithmeticFusedPathDeclarationSquare.diagram W R(rn f n)(rn f k)(rn f u)(rn f a)(rn f B)(rn f s)(rn f ar)(rn f br)(rn f ur)(rn f total))->derives J(rename_formula f X)):derives G X.
Proof.
 destruct sb as [E0 [L0 [m0 f0]]],sa as [E1 [L1 [m1 f1]]],su as [E2 [L2 [m2 f2]]],
 old as [E3 [L3 [m3 f3]]],next as [E4 [L4 [m4 f4]]],shift as [E5 [L5 [m5 f5]]],
 cod as [E6 [L6 [m6 f6]]],arg as [E7 [L7 [m7 f7]]].
 pose(V:=sum[E0;E1;E2;E3;E4;E5;E6;E7]).
 eapply(ArithmeticProjectedRawInput.fresh G V X);intros J g R m mt.
 apply(go J g(rn g V)R m);apply and_intro;[exact mt|apply and_intro;[exact(m _ depth)|]].
 do 7 (apply and_intro;[shelve|]);shelve. Unshelve.
 all: first [exact(place _ _ _ V _ _ _ _ _ m m0 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f0 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m1 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f1 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m2 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f2 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m3 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f3 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m4 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f4 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m5 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f5 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m6 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f6 mt)
 |exact(place _ _ _ V _ _ _ _ _ m m7 ltac:(unfold V;ArithmeticFusedZeroSelection.pick) f7 mt)].
Qed.
End ArithmeticFusedPathDeclarationSquareRows.
Print Assumptions ArithmeticFusedPathDeclarationSquareRows.collect.
