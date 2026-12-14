(** Edges admissible in the finite lambda graph are quantified at the
    smaller scalar bound. Its target context is the first tuple field:
    the tail's seventeen pair levels also pay for one context extension.
    This permits elimination of the graph for any bounded vertex property. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteBounds ArithmeticFusedSymbolicSiteGraph
 ArithmeticFusedSymbolicVectorCode ArithmeticGuardedStreamCertificate ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticTermTowerBounds
 ArithmeticContextInsertionSyntax ArithmeticTreeCodes.
Module ArithmeticFusedSymbolicPathPrices.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation bound:=ArithmeticFusedSymbolicSiteGraph.bound. Local Abbreviation lim:=ArithmeticFusedSymbolicSiteGraph.ceiling.
Local Abbreviation vertex:=ArithmeticFusedSymbolicSiteGraph.vertex. Local Abbreviation st:=ArithmeticFusedSymbolicSite.state. Local Abbreviation xt:=(binary GExtend).
Definition slots D (s:nat->term)(i:nat):=match i with 0=>D|S j=>s j end.
Definition slot G k B s (whole:derives G (Le (ArithmeticFusedSymbolicVectorCode.code k s)B))i(hi:i<k):derives G (Le(s i)B).
Proof. eapply transitive;[|exact whole]. pose proof (ArithmeticCallBounds.field i (ArithmeticFusedSymbolicVectorCode.fields k s) G) as pay;
 rewrite ArithmeticFusedSymbolicVectorCode.fields_nth in pay by exact hi;exact pay. Defined.
Definition original G Q p q D s (d:derives G (Le D(bound Q p q)))(ss:derives G (st Q p q s)):derives G (Le (vertex s D)(lim Q p q)).
Proof. unfold vertex,lim;apply ArithmeticGuardedStreamCertificate.tuple_bound;cbn [ArithmeticGuardedStreamCertificate.bounded];repeat split;
 first [exact tt|exact d|eapply transitive;[eapply ArithmeticFusedSymbolicSiteBounds.field;[exact ss|lia]|apply ArithmeticAdditionCancellation.extend_right]]. Qed.
Definition raised G Q p q D s a (d:derives G (Le D(bound Q p q)))(b:derives G (Le a(bound Q p q)))(ss:derives G (st Q p q s)):
 derives G (Le (vertex s (xt D a))(lim Q p q)).
Proof.
 pose (B:=bound Q p q). pose (v:=fun i=>if Nat.eqb i 0 then D else a).
 assert (args:forall i,derives G (Le(v i)B)) by (intro i;unfold v;destruct (i =? 0);assumption).
 pose proof (expression_bound (xt(Var 0)(Var 1))G v B args) as h;rewrite ArithmeticContextInsertionSyntax.binary_subst in h.
 unfold vertex,lim;change (derives G (Le (ArithmeticTreeCodes.pair_term (xt D a) (tuple_term (ArithmeticFusedSymbolicVectorCode.fields 17 s)))(iterate (36+36*17)B))).
 rewrite iterate_add;apply ArithmeticGuardedStreamCertificate.pair_bound.
 - eapply transitive;[exact h|apply height_monotone;vm_compute;lia].
 - apply ArithmeticGuardedStreamCertificate.tuple_bound;cbn [ArithmeticFusedSymbolicVectorCode.fields ArithmeticGuardedStreamCertificate.bounded];repeat split;
   first [exact tt|eapply transitive;[eapply ArithmeticFusedSymbolicSiteBounds.field;[exact ss|lia]|apply ArithmeticAdditionCancellation.extend_right]].
Qed.
End ArithmeticFusedSymbolicPathPrices.
Print Assumptions ArithmeticFusedSymbolicPathPrices.raised.
