(** The de Bruijn cutoff counts exactly the binders entered since the
    original capture. Domain projection keeps it fixed; codomain projection
    and retained-lambda projection increment it with the target depth. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFusedSymbolicSiteGraph ArithmeticFusedSymbolicSiteStep ArithmeticFusedSymbolicPathInvariant ArithmeticFusedSymbolicPathPrices
 ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedGraph ArithmeticFusedSymbolicSortedEdge ArithmeticFusedSymbolicSortedPathInvariant
 ArithmeticFusedSymbolicCapturedRoot ArithmeticFusedSymbolicVectorClock ArithmeticParallelPassObservation ArithmeticDigitBounds.
Module ArithmeticFusedSymbolicVariableDepth.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation slots:=ArithmeticFusedSymbolicPathPrices.slots.
Local Abbreviation path:=ArithmeticFusedSymbolicSiteGraph.path. Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex.
Local Abbreviation spath:=ArithmeticFusedSymbolicSortedGraph.path. Local Abbreviation sv:=ArithmeticFusedSymbolicSortedGraph.vertex.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let x:=constr:(and_right _ _ _ h) in field x].
Definition depth n0 k n:=Eq (Add n0 k)n.
Definition same G n0 k n k' n' (h:derives G (depth n0 k n))(ek:derives G (Eq k' k))(en:derives G (Eq n' n)):derives G (depth n0 k' n').
Proof. eapply transitivity;[apply addition_right;exact ek|eapply transitivity;[exact h|apply symmetry;exact en]]. Defined.
Definition lift G n0 k n k' n' (h:derives G (depth n0 k n))(ek:derives G (Eq k'(Succ k)))(en:derives G (Eq n'(Succ n))):derives G (depth n0 k' n').
Proof. eapply transitivity;[apply addition_right;exact ek|eapply transitivity;[apply arithmetic,addition_successor|eapply transitivity;[apply successor;exact h|apply symmetry;exact en]]]. Defined.
Definition below G n0 k n (h:derives G (depth n0 k n)):derives G (Le k n).
Proof. eapply right_equality;[exact h|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition full_formula:=depth (Var 18)(Var 3)(Var 1).
Definition sorted_formula:=depth (Var 13)(Var 3)(Var 1).
Definition full G Q p q root D0 s D n0 (base:derives G (depth n0(root 2)(root 0)))(history:derives G (path Q p q (vertex root D0)s D)):derives G (depth n0(s 2)(s 0)).
Proof.
 eapply (ArithmeticFusedSymbolicPathInvariant.travel G Q p q root D0 s D full_formula (fun _=>n0));[constructor|exact base|exact history|].
 intros J f u E a v m old next prior;pose (edge:=and_right _ _ _ next).
 eapply (lift J (rn f n0)(u 2)(u 0));[exact prior|field edge|field edge]. Qed.
Definition initial G Q p q (r:nat->term)t x h y j rounds H K s D (history:derives G (path Q p q (ArithmeticFusedSymbolicCapturedRoot.root Q r t x h y j rounds H K)s D)):
 derives G (depth (r 0)(s 2)(s 0)).
Proof. eapply (full G Q p q (ArithmeticFusedSymbolicCapturedRoot.slots Q r t x h y j rounds H K)(r 1)s D (r 0));[apply arithmetic,addition_zero|exact history]. Qed.
Definition sorted G Q Z p root s n0 (site:derives G (ArithmeticFusedSymbolicSortedSite.state Q Z p root))
 (base:derives G (depth n0(root 3)(root 1)))(history:derives G (spath Q Z p (sv root)s)):derives G (depth n0(s 3)(s 1)).
Proof.
 eapply (ArithmeticFusedSymbolicSortedPathInvariant.travel G Q Z p root s sorted_formula (fun _=>n0));[constructor|exact site|exact base|exact history|].
 intros J f c u v a b m old new edge prior;pose (branch:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ edge))).
 destruct c;[eapply (lift J (rn f n0)(u 3)(u 1))|eapply (same J (rn f n0)(u 3)(u 1))];[exact prior|field branch|field branch|exact prior|field branch|field branch].
Qed.
End ArithmeticFusedSymbolicVariableDepth.
Print Assumptions ArithmeticFusedSymbolicVariableDepth.initial.
Print Assumptions ArithmeticFusedSymbolicVariableDepth.sorted.
