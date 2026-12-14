(** At a reached variable below the cutoff the bounded path map supplies
    the original target lookup for its actual classifier readback. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedSourceLeafPackets ArithmeticFusedPathDeclaration
 ArithmeticFusedSymbolicOffsetSite ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicDeclarationMap
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicFreshLookup
 ArithmeticProjectedBinderBudget ArithmeticTypingOffsetParameters ArithmeticTypedSourceTransfer ArithmeticCapturedBinderRows
 ArithmeticParallelPassObservation ArithmeticTermTowerBounds ArithmeticDiscreteOrder.
Module ArithmeticFusedPathDeclarationLookup.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation cfg:=ArithmeticFusedSymbolicOffsetSite.config. Local Abbreviation site:=ArithmeticFusedSymbolicOffsetSite.site.
Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target. Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation get Q D i X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[D;i;X]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let rest:=constr:(and_right _ _ _ h) in field rest].
Theorem below G Q F T A budget r p q root D0 s D i X x h V
 (ready:derives G(cfg Q F T A budget r))(incl:derives G(ArithmeticTypedSourceTransfer.includes Q(dst F T A)))
 (fr:derives G(frame p))(base:derives G(site Q F r(root 0)(root 2)(root 1)D0(root 3)))
 (zero_cut:derives G(Eq(root 2)Zero))(hit:derives G(path Q p q(vertex root D0)s D))(formed:derives G(wf (dst F T A)(s 0)D))
 (before:derives G(Le(Succ i)(s 2)))(lookup:derives G(get Q(s 1)i X))(classifier:derives G(row Q(s 0)(s 2)(s 3)X x h V)):
 derives G(get (dst F T A)D i V).
Proof.
 pose (guard:=ArithmeticFusedPathDeclaration.travel _ _ _ _ _ _ _ _ _ _ _ _ _ ready fr base zero_cut hit).
 pose (alloc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ ready))).
 pose (bound:=ArithmeticDiscreteOrder.reflects _ _ _ (field_bound _ _ _ (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.ReadN)
 [s 0;x;h;V]0 (and_right _ _ _ classifier))).
 eapply (ArithmeticFusedSymbolicDeclarationMap.resolve G Q F T A(s 0)(s 2)(s 3)(s 1)D i X x h V).
 - exact (and_left _ _ _ alloc).
 - exact incl.
 - eapply transitive;[exact bound|eapply transitive;[field ready|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|field alloc]]].
 - exact (imp_elim _ _ _ guard formed).
 - exact before.
 - exact lookup.
 - exact classifier.
Qed.
End ArithmeticFusedPathDeclarationLookup.
Print Assumptions ArithmeticFusedPathDeclarationLookup.below.
