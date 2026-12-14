(** Every selected product child extends the same root path. The spare
    components are bounded by their containing input and output products,
    including when the projection selects the codomain. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSortedSite ArithmeticFusedSymbolicSortedEdge ArithmeticFusedSymbolicSortedGraph
 ArithmeticFusedPathClosure ArithmeticGuardedStreamCertificate ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticClauseFormula ArithmeticLocalAssignments
 ArithmeticFiniteComprehension ArithmeticUniversalBlocks ArithmeticParallelPassObservation.
Module ArithmeticFusedSymbolicSortedReach.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSortedGraph.ArithmeticFusedSymbolicSortedGraph ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation bound:=ArithmeticFusedSymbolicSortedSite.bound. Local Abbreviation state:=ArithmeticFusedSymbolicSortedSite.state.
Local Abbreviation link:=ArithmeticFusedSymbolicSortedEdge.link. Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation fit:=ArithmeticFusedSymbolicSortedSite.fit.
Local Abbreviation pi:=(binary TPi).
Definition vertex_bound G Q Z p s (site:derives G (state Q Z p s)):derives G (Le (vertex s)(ceiling Q Z p)).
Proof. unfold vertex,ceiling;apply ArithmeticGuardedStreamCertificate.tuple_bound;cbn [ArithmeticGuardedStreamCertificate.bounded];repeat split;first [exact tt|eapply fit;[exact site|lia]]. Qed.
Definition component G c s n a L (eq:derives G (Eq s (pi (if c:bool then n else a)(if c then a else n))))(cap:derives G (Le s L)):derives G (Le n L).
Proof. destruct c;cbn in eq.
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.first_bound|eapply left_equality;[exact eq|exact cap]].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticBinaryConstructors.second_bound|eapply left_equality;[exact eq|exact cap]].
Qed.
Definition assignment a b (s v:nat->term) i:=match i with 0=>a|1=>b|S(S j)=>if j <?13 then s j else v(j-13) end.
Definition local_rule G c Q Z p table a b s v (old:derives G (state Q Z p s))(new:derives G (state Q Z p v))(ed:derives G (link c Q s v a b))
 (cl:derives G (closed Q Z p table))(mem:derives G (member table(vertex s))):derives G (member table(vertex v)).
Proof.
 pose (pair:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ ed))).
 assert (a0:derives G (Le a(bound Q Z p))) by (eapply (component G c (s 5)a(v 5));[destruct c;exact (and_left _ _ _ pair)|exact (fit _ _ _ _ _ old 5 ltac:(lia))]).
 assert (b0:derives G (Le b(bound Q Z p))) by (eapply (component G c (s 9)b(v 9));[destruct c;exact (and_left _ _ _ (and_right _ _ _ pair))|exact (fit _ _ _ _ _ old 9 ltac:(lia))]).
 pose (xs:=assignment a b s v).
 assert (all:forall i,i<28->derives G (Le (xs i)(bound Q Z p))).
 { intros [|[|j]] h;[exact a0|exact b0|]. unfold xs,assignment;destruct(j <?13)eqn:e;[apply Nat.ltb_lt in e;exact (fit _ _ _ _ _ old j e)|
 apply Nat.ltb_ge in e;eapply fit;[exact new|lia]]. }
 assert (row:derives G (one c Q Z p table)) by (destruct c;[exact (and_right _ _ _ cl)|exact (and_left _ _ _ cl)]).
 pose proof (ArithmeticUniversalBlocks.assigned 28 G _ _ xs all row) as k.
 rewrite rule_sub,!parameters_assign,ArithmeticLocalAssignments.assign_up in k.
 unfold rule,link,state,ArithmeticFusedSymbolicSite.ArithmeticFusedSymbolicSite.receipt,vertex,ren,sub in k.
 change (rename_term (fun i=>28+i) ?t) with (up 28 t) in k;repeat rewrite ArithmeticLocalAssignments.assign_up in k.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ k old) new) ed) mem).
Qed.
Definition root G Q Z p s (ss:derives G (state Q Z p s)):derives G (path Q Z p (vertex s)s).
Proof. apply ArithmeticFusedPathClosure.identity;exact (vertex_bound _ _ _ _ _ ss). Defined.
Definition extend G c Q Z p root0 a b s v (old:derives G (state Q Z p s))(new:derives G (state Q Z p v))(ed:derives G (link c Q s v a b))
 (start:derives G (path Q Z p root0 s)):derives G (path Q Z p root0 v).
Proof. eapply ArithmeticFusedPathClosure.compose;[exact start|].
 eapply ArithmeticFusedPathClosure.edge;[exact (vertex_bound _ _ _ _ _ old)|exact (vertex_bound _ _ _ _ _ new)|].
 intros J f m table cap cl mem;rewrite guard_ren,guard_inst in cl;rewrite vertex_ren in mem|-*.
 eapply (local_rule J c (rename_parameters f Q)(rename_parameters f Z)(ren f p)table (rn f a)(rn f b)(ren f s)(ren f v));
 [rewrite <-ArithmeticFusedSymbolicSortedSite.state_ren;apply m;exact old|rewrite <-ArithmeticFusedSymbolicSortedSite.state_ren;apply m;exact new|
 rewrite <-ArithmeticFusedSymbolicSortedEdge.link_ren;apply m;exact ed|exact cl|exact mem]. Qed.
End ArithmeticFusedSymbolicSortedReach.
Print Assumptions ArithmeticFusedSymbolicSortedReach.extend.
