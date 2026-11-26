(** Substitute at both ends of the original application's result read.
    The two raw terms and the scope of the second are constructed in EA. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourcePackets ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection
 ArithmeticDomainSyntax ArithmeticProjectedRawInput ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticReadbackScopeBounds
 ArithmeticReadbackScopeSyntax ArithmeticReadbackScopes ArithmeticFusedZeroSelection.
Module ArithmeticDevelopedApplicationInputs.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wmove:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation smove:=ArithmeticProjectedRawInput.scoped_up. Local Abbreviation val:=ArithmeticProjectedRawInput.value.
Local Ltac lift m H law:=let v:=fresh in pose proof(m _ H)as v;rewrite law in v;exact v.
Definition raw G B n k u t y (V:val G B n k u t y):wit G Substitute [k;u;t;y].
Proof. destruct V as [R M P _ _];eexists;exists R;split;eassumption. Defined.
Definition output G n k u x T F:=forall J f s t,mv G J f->
 wit J Substitute[rn f k;rn f u;rn f x;s]->wit J Substitute[rn f k;rn f u;rn f T;t]->sc J(rn f n)t->derives J(rename_formula f F).
Definition scoped G n k u x T F (cut:derives G(Le k n))(su:sc G n u)(sx:sc G(Succ n)x)(st:sc G(Succ n)T)(go:output G n k u x T F):derives G F.
Proof.
 pose(B:=ArithmeticFusedZeroSelection.sum[n;u;x;T]).
 assert(nn:derives G(Le n B))by(unfold B;ArithmeticFusedZeroSelection.pick).
 assert(uu:derives G(Le u B))by(unfold B;ArithmeticFusedZeroSelection.pick).
 assert(xx:derives G(Le x B))by(unfold B;ArithmeticFusedZeroSelection.pick).
 assert(tt:derives G(Le T B))by(unfold B;ArithmeticFusedZeroSelection.pick).
 eapply(ArithmeticProjectedRawInput.observe G B n k u x F su sx cut nn uu xx);intros J f s m v.
 eapply(ArithmeticProjectedRawInput.observe J(rn f B)(rn f n)(rn f k)(rn f u)(rn f T)_ (smove _ _ _ _ _ m su)(smove _ _ _ _ _ m st)(m _ cut)(m _ nn)(m _ uu)(m _ tt)).
 intros K g t more w;rewrite ArithmeticDomainSyntax.rename_formula_comp. pose(merged:=join _ _ _ _ _ m more).
 pose(a:=wmove _ _ _ _ _ more(raw _ _ _ _ _ _ _ v));cbn [map] in a;repeat rewrite rename_term_comp in a.
 pose(b:=raw _ _ _ _ _ _ _ w);repeat rewrite rename_term_comp in b.
 pose(c:=ArithmeticProjectedRawInput.scope _ _ _ _ _ _ _ w);rewrite rename_term_comp in c.
 exact(go K _ (rn g s)t merged a b c).
Qed.
Theorem both G Q n k u x h T F (mq:derives G(conditions Q))(cut:derives G(Le k n))(su:sc G n u)(rd:derives G(read Q(Succ n)x h T))(go:output G n k u x T F):derives G F.
Proof.
 eapply(ArithmeticProjectedRawInput.fresh G(ArithmeticReadbackScopeBounds.limit(syntax_bound Q)(normal_bound Q))F);intros J f R m mr;rewrite ArithmeticReadbackScopeBounds.limit_rename in mr.
 pose proof(m _ mq)as mm;rewrite conditions_rename in mm. pose proof(m _ rd)as rr;rewrite ArithmeticTypedSourcePackets.read_rename in rr.
 pose(endpt:=fun b=>ArithmeticReadbackScopes.scoped J ArithmeticReadbackScopeSyntax.NormalRead b (rn f(normal_bound Q))(rn f(syntax_bound Q))_
 (rn f(syntax_table Q))(rn f(normal_table Q))R(Succ(rn f n))(rn f x)(rn f h)(rn f T)(reflexive _ _)(original_model _ _ mm)mr(normal_model _ _ mm)rr).
 eapply(scoped J(rn f n)(rn f k)(rn f u)(rn f x)(rn f T)_ (m _ cut)(smove _ _ _ _ _ m su));[exists (ArithmeticReadbackScopeBounds.limit(rn f(syntax_bound Q))(rn f(normal_bound Q))),R;split;[exact mr|exact(endpt false)]|exists (ArithmeticReadbackScopeBounds.limit(rn f(syntax_bound Q))(rn f(normal_bound Q))),R;split;[exact mr|exact(endpt true)]|].
 intros L g s t next a b c;rewrite ArithmeticDomainSyntax.rename_formula_comp;repeat rewrite rename_term_comp in a;repeat rewrite rename_term_comp in b;repeat rewrite rename_term_comp in c.
 exact(go L _ s t(join _ _ _ _ _ m next)a b c).
Qed.
End ArithmeticDevelopedApplicationInputs.
Print Assumptions ArithmeticDevelopedApplicationInputs.both.
