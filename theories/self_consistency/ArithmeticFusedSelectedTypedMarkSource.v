(** Complete subtree validity of both recursively signed original inputs
    in the single query used across offset copies and subsequent sweeps. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankedRedexCases ArithmeticUniformRankedNodes
 ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkGood ArithmeticFusedSelectedTypedMarkNodes
 ArithmeticFusedSelectedTypedMarkLookup ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedQuerySource ArithmeticFusedSelectedOperandLookup
 ArithmeticFusedOccurrenceCopyShiftQuery ArithmeticFusedOccurrenceCopyTreeLive.
Module ArithmeticFusedSelectedTypedMarkSource.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation book:=ArithmeticFusedSelectedTypedMarkQuery.book. Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap.
Local Abbreviation source:=ArithmeticFusedSelectedOperandLookup.motive. Local Abbreviation base:=ArithmeticFusedOccurrenceCopyShiftQuery.base.
Local Abbreviation result:=ArithmeticFusedOccurrenceCopyShiftQuery.motive. Local Abbreviation seed:=ArithmeticFusedSelectedTypedMarkNodes.seed.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation row:=ArithmeticFusedSelectedTypedMark.row. Local Abbreviation rank:=ArithmeticRankedRedexCases.model_at.
Local Abbreviation ent:=ArithmeticRankedRedexCases.entry. Local Abbreviation good:=ArithmeticFusedOccurrenceCopyTreeLive.good.
Definition shifted G X Z w p(B:derives G(book X Z w(p 31)))(L:p 30=cap X w):seed G(base source)X Z p.
Proof. pose(initial:=ArithmeticFusedSelectedTypedMarkLookup.seeded G X Z w p B L).
 intros K f n D a x T o mv orig own neutral sn sa sl;eapply ArithmeticFusedOccurrenceCopyShiftQuery.source;[exact sn|exact sa|exact sl|eapply initial;eassumption]. Qed.
Theorem tree G X Z w p n D t T l d g h (M:derives G(ArithmeticSelectedStampLeaves.ready X))(S:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))
 (P:derives G(rank(pars p)))(B:derives G(book X Z w(p 31)))(L:p 30=cap X w)(R:derives G(row X Z n D t T l))(H:derives G(ent(pars p)d n t l g h)):
 derives G(good(result source)p n t l).
Proof. eapply ArithmeticFusedSelectedTypedMarkGood.tree;[exact M|exact S|exact P|exact(shifted _ _ _ _ _ B L)|exact R|exact H]. Qed.
End ArithmeticFusedSelectedTypedMarkSource.
Print Assumptions ArithmeticFusedSelectedTypedMarkSource.tree.
