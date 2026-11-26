(** At an index above the captured variable, raw substitution cancels
    the last weakening. The actual target lookup is normal in its
    well-formed context, so the recorded classifier read returns it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport
 ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedSourceTransfer ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets
 ArithmeticCapturedBinderRows ArithmeticTypingOffsetParameters ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicFreshLookup ArithmeticFusedSymbolicDeclarationRead
 ArithmeticFusedPathDeclarationGap ArithmeticFusedPathDeclarationSelected ArithmeticFusedPathDeclarationOlderMap ArithmeticFusedPathDeclarationOlder
 ArithmeticParallelPassObservation ArithmeticDiscreteOrder ArithmeticCallBounds ArithmeticProjectedBinderBudget ArithmeticTypingOffsetSetup.
Module ArithmeticFusedPathDeclarationOlderEndpoint.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module M:=ArithmeticFusedPathDeclarationOlderMap.ArithmeticFusedPathDeclarationOlderMap.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation ext:=(binary GExtend).
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation get Q C i T:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[C;i;T]).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Theorem older G Q F T A budget r p q root s D i X x h y
 (ready:derives G(cfg Q F T A budget r))(incl:derives G(ArithmeticTypedSourceTransfer.includes Q(dst F T A)))(fr:derives G(frame p))
 (base:derives G(site Q F r(root 0)(root 2)(root 1)(r 1)(root 3)))(zero_cut:derives G(Eq(root 2)Zero))
 (root_ctx:derives G(Eq(root 1)(ext(r 1)(r 3))))(hit:derives G(path Q p q(vertex root(r 1))s D))(formed:derives G(wf(dst F T A)(s 0)D))
 (above:derives G(Le(s 2)i))(lk:derives G(get Q(s 1)(Succ i)X))(obs:derives G(row Q(s 0)(s 2)(s 3)X x h y)):
 derives G(get(dst F T A)D i y).
Proof.
 pose(tr:=ArithmeticFusedPathDeclarationOlder.travel _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut root_ctx hit).
 pose(boxed:=M.at_lookup _ _ _ _ _ _ _ _ _ tr above lk).
 pose(jb:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ Substitute[s 2;s 3;X;x]0 (and_left _ _ _ obs))).
 pose(room:=ArithmeticCallBounds.forget_successor _ _ _ (ArithmeticFusedPathDeclarationSelected.source_room _ _ _ _ _ _ _ _ ready jb)).
 eapply M.open0;[exact boxed|];intros J f a V move w;rewrite fact_rename.
 pose proof(move _ ready)as rr;rewrite ArithmeticFusedSymbolicOffsetSite.config_ren in rr.
 pose(mm:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rr)))).
 pose proof(move _ incl)as ii;rewrite ArithmeticTypedSourceTransfer.includes_rename in ii.
 pose proof(move _ formed)as fw;unfold wf in fw;rewrite ArithmeticNormalizedFacts.fact_rename in fw.
 pose proof(move _ obs)as cc;rewrite ArithmeticCapturedBinderRows.row_ren in cc.
 pose(P:=rename_parameters f Q). pose(H:=O.rename_parameters f F). pose(v:=ren f s). pose(Z:=dst H(rn f T)(rn f A)).
 pose(sc:=and_left _ _ _ w). pose(first:=and_left _ _ _ (and_right _ _ _ w)).
 pose(last:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ w))). pose(get0:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ w))).
 pose(eq:=ArithmeticFusedPathDeclarationGap.cancel J H(rn f(r 0))(v 2)a V(rn f X)(syntax_bound P)(syntax_table P)(v 3)(rn f x)
 mm (original_model _ _ (and_left _ _ _ rr))(move _ room)sc first last(and_left _ _ _ cc)).
 pose(rrd:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ ii cc).
 assert (read:derives J(ArithmeticTypedSourcePackets.read Z(v 0)V(rn f h)(rn f y))) by (eapply ArithmeticFactTransport.transport;[|exact (and_right _ _ _ rrd)];eqs).
 pose(end0:=ArithmeticFusedSymbolicDeclarationRead.identity J Z(v 0)(rn f D)(rn f i)V(rn f h)(rn f y)(and_left _ _ _ (and_right _ _ _ rr))fw get0 read).
 eapply ArithmeticFactTransport.transport;[|exact get0];eqs.
Qed.
End ArithmeticFusedPathDeclarationOlderEndpoint.
Print Assumptions ArithmeticFusedPathDeclarationOlderEndpoint.older.
