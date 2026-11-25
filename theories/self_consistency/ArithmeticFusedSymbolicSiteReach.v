(** Reflexivity and the actual one-link successor rule at a captured
    root with a named target context. The edge and its two tuple codes
    are paid out of the same fixed envelope. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteBounds ArithmeticFusedSymbolicSiteStep
 ArithmeticFusedSymbolicTargetWindow ArithmeticFusedSymbolicSiteGraph ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseFormula
 ArithmeticGuardedStreamCertificate ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticFusedPathClosure
 ArithmeticTreeCodes ArithmeticParallelPassObservation ArithmeticFiniteComprehension.
Module ArithmeticFusedSymbolicSiteReach.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedSymbolicSiteGraph.ArithmeticFusedSymbolicSiteGraph ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub. Local Abbreviation rn:=rename_term.
Local Abbreviation state:=ArithmeticFusedSymbolicSite.state. Local Abbreviation point:=ArithmeticFusedSymbolicSiteStep.point.
Local Abbreviation win:=ArithmeticFusedSymbolicTargetWindow.window. Local Abbreviation limit:=ArithmeticFusedSymbolicSiteBounds.limit.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation member:=ArithmeticFiniteComprehension.member. Local Abbreviation paid:=ArithmeticFusedSymbolicSiteBounds.field.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition context_bound G Q p q s D (st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D)):derives G (Le D (bound Q p q)).
Proof. pose (bs:=ArithmeticFusedSymbolicTargetWindow.fields _ _ _ _ _ st).
 eapply transitive;[eapply ArithmeticFusedSymbolicTargetWindow.bound;[exact w|field bs]|apply ArithmeticDigitBounds.extend_left]. Defined.
Definition vertex_bound G Q p q s D (st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D)):
 derives G (Le (vertex s D)(ceiling Q p q)).
Proof. unfold vertex,ceiling;apply ArithmeticGuardedStreamCertificate.tuple_bound;cbn [ArithmeticGuardedStreamCertificate.bounded].
 repeat split;first [exact tt|exact (context_bound _ _ _ _ _ _ st w)|eapply transitive;[eapply paid;[exact st|lia]|apply ArithmeticAdditionCancellation.extend_right]]. Qed.
Definition assignment D ann (s v:nat->term) i:=match i with 0=>D|1=>ann|S(S j)=>if j <? 17 then s j else v (j-17) end.
Definition local_rule G Q p q table D ann s v (st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D))
 (ed:derives G (point Q p q s ann v))(cl:derives G (closed Q p q table))(mem:derives G (member table (vertex s D))):
 derives G (member table (vertex v (xt D(v 17)))).
Proof.
 pose (vst:=and_left _ _ _ ed). pose (lk:=and_right _ _ _ ed).
 assert (ab:derives G (Le ann (limit Q p q))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|].
   eapply left_equality;[exact (and_left _ _ _ lk)|exact (paid _ _ _ _ _ st 4 ltac:(lia))]. }
 assert (vb:derives G (Le (v 17)(limit Q p q))).
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor;apply ArithmeticBinaryConstructors.first_bound|].
   eapply left_equality;[exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ lk)))|exact (paid _ _ _ _ _ st 8 ltac:(lia))]. }
 pose (xs:=assignment D ann s v).
 assert (all:forall i,i<37->derives G (Le (xs i)(bound Q p q))).
 { intros [|[|j]] h.
   - exact (context_bound _ _ _ _ _ _ st w).
   - eapply transitive;[exact ab|apply ArithmeticAdditionCancellation.extend_right].
   - eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right].
   unfold xs,assignment;destruct (j <? 17) eqn:b;[apply Nat.ltb_lt in b;exact (paid _ _ _ _ _ st j b)|].
   apply Nat.ltb_ge in b;destruct (Nat.eq_dec (j-17) 17) as [->|ne];[exact vb|eapply paid;[exact vst|lia]]. }
 pose proof (ArithmeticUniversalBlocks.assigned 37 G _ _ xs all cl) as k.
 rewrite rule_sub,parameters_assign,ArithmeticLocalAssignments.assign_up in k.
 unfold rule,point,ArithmeticFusedSymbolicSiteStep.link,state,ArithmeticFusedSymbolicSite.receipt,vertex,ren,sub in k.
 change (rename_term (fun i=>37+i) ?t) with (up 37 t) in k;repeat rewrite ArithmeticLocalAssignments.assign_up in k.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ k st) ed) mem).
Qed.
Definition root G Q p q s D (st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D)):
 derives G (path Q p q (vertex s D)s D).
Proof. apply ArithmeticFusedPathClosure.identity;exact (vertex_bound _ _ _ _ _ _ st w). Defined.
Definition extend G Q p q root0 s D ann v (st:derives G (state Q p q s))(w:derives G (win (normal_bound Q)(s 1)D))
 (ed:derives G (point Q p q s ann v))(prior:derives G (path Q p q root0 s D)):derives G (path Q p q root0 v (xt D(v 17))).
Proof.
 eapply ArithmeticFusedPathClosure.compose;[exact prior|].
 eapply ArithmeticFusedPathClosure.edge;[exact (vertex_bound _ _ _ _ _ _ st w)| |].
 - apply (vertex_bound _ _ _ _ _ _ (and_left _ _ _ ed));eapply ArithmeticFusedSymbolicTargetWindow.extend;[exact st|exact (and_right _ _ _ ed)|exact w].
 - intros J f m table cap cl mem;rewrite guard_ren,guard_inst in cl;rewrite vertex_ren in mem|-*;rewrite ArithmeticBinaryConstructors.binary_rename.
   eapply (local_rule J (rename_parameters f Q)(ren f p)(ren f q)table (rn f D)(rn f ann)(ren f s)(ren f v)).
   + rewrite <-ArithmeticFusedSymbolicSite.state_ren;apply m;exact st.
   + change (derives J (win (rn f(normal_bound Q))(rn f(s 1))(rn f D)));rewrite <-ArithmeticFusedSymbolicTargetWindow.window_ren;apply m;exact w.
   + rewrite <-ArithmeticFusedSymbolicSiteStep.point_ren;apply m;exact ed.
   + exact cl.
   + exact mem.
Qed.
End ArithmeticFusedSymbolicSiteReach.
Print Assumptions ArithmeticFusedSymbolicSiteReach.extend.
