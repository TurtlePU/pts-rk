(** The fixed history observers can rebuild the lexical tables at each
    application or binder without paying for the sizes of older tables. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedLabelCeiling ArithmeticRankedSubstitutionNodeData ArithmeticGuardedStampProgram ArithmeticGuardedStampConstructors ArithmeticSelectedStampProgram ArithmeticSelectedStampViews ArithmeticSelectedStampConstructors ArithmeticGuardedShiftStorage ArithmeticStampGuardCompaction ArithmeticOffsetShiftEnvelopes ArithmeticUniformStampBounds ArithmeticUniformStampObservers ArithmeticUniformRankedNodes.
Module ArithmeticUniformLexicalNodes.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticUniformRankedNodes.ArithmeticUniformRankedNodes.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Abbreviation V:=ArithmeticUniformStampObservers.guard_size.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation dom:=ArithmeticRankedLabelCeiling.domain.
Local Abbreviation models:=ArithmeticUniformStampObservers.models.
Local Abbreviation row:=ArithmeticUniformStampObservers.row.
Local Abbreviation guard:=ArithmeticGuardedStampProgram.guarded.
Local Abbreviation selection:=ArithmeticSelectedStampProgram.selected.
Local Abbreviation limit:=ArithmeticOffsetShiftEnvelopes.limit.
Definition gr (b v:bool):=if b then ArithmeticGuardedStampProgram.Binder v else ArithmeticGuardedStampProgram.ApplyNode.
Definition sr (b v:bool):=if b then ArithmeticSelectedStampProgram.Binder v else ArithmeticSelectedStampProgram.AppNode.
Definition slots k (s:fs) i a (j:nat):=match j with 0=>s 1|1=>i|2=>a|3=>s 2|4=>s 3|5=>s 4|6=>s 5|7=>grade k s|8=>dom k s|_=>Zero end.
Definition max (p:fs):=ArithmeticGuardedShiftStorage.span (ArithmeticStampGuardCompaction.needed (rank p) (p 1)).
Definition rank_max G p:derives G (Le (rank p) (max p)).
Proof. eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]. Defined.
Definition select_fee G p n t l i a (N:derives G (Le n (rank p))) (T:derives G (Le t (rank p))) (L:derives G (Le l (rank p))) (I:derives G (Le i (rank p))) (A:derives G (Le a (rank p))):
 derives G (Le (ArithmeticSelectedStampProgram.query n i t l a) (V p)).
Proof.
 eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];change (derives G (Le (ArithmeticSelectedStampProgram.query n i t l a) (ArithmeticSelectedStampProgram.query (max p) (max p) (max p) (max p) (max p)))).
 repeat first [apply reflexive|eapply transitive;[eassumption|apply rank_max]|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition guard_fee G p n t l (N:derives G (Le n (rank p))) (T:derives G (Le t (rank p))) (L:derives G (Le l (rank p))):
 derives G (Le (ArithmeticGuardedStampProgram.query n t l) (V p)).
Proof.
 eapply transitive;[|apply ArithmeticDigitBounds.extend_left];change (derives G (Le (ArithmeticGuardedStampProgram.query n t l) (ArithmeticGuardedStampProgram.query (max p) (max p) (max p)))).
 repeat first [apply reflexive|eapply transitive;[eassumption|apply rank_max]|apply ArithmeticStructuralCallBounds.pair_monotone].
Defined.
Definition fields G p k (s:fs) i a (P:derives G (parent p k s)) (L:derives G (first p k s)) (R:derives G (second p k s)) (D:derives G (Le (dom k s) (p 0))) (I:derives G (Le i (rank p))) (A:derives G (Le a (rank p))):
 forall j,derives G (Le (slots k s i a j) (V p)).
Proof.
 pose (left:=fun j=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ j (and_left _ _ _ L));pose (right:=fun j=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ j (and_left _ _ _ R)).
 pose (root:=fun j=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ j P).
 assert (g:derives G (Le (rank p) (V p))) by (eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [rank p;rank p;rank p] 0)|apply guard_fee;apply reflexive]).
 intros [|[|[|[|[|[|[|[|[|j]]]]]]]]]. all:eapply transitive;[|exact g].
 all:first [exact (root 1)|exact I|exact A|exact (left 2)|exact (right 2)|exact (left 3)|exact (right 3)|exact (root 4)|eapply transitive;[exact D|apply ArithmeticUniformStampBounds.grade_room]|apply zero].
Defined.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let q:=fresh in pose proof (and_right _ _ _ H) as q;get q].
Definition selpars (p:fs):=ArithmeticSelectedStampViews.parameters (V p) (p 9) (p 6) (limit(p 1)).
Definition sel (p:fs):=selection (p 9) (V p).
Definition gd (p:fs):=guard (p 10) (V p).
Definition bound_body (p:fs) (b:bool) (s:fs):=if b then sel p (Succ(s 1)) Zero (s 3) (s 5) (s 10) else Eq Zero Zero.
Theorem selected G p b v s i a (M:derives G (models p)) (P:derives G (parent p (shape b v) s)) (L:derives G (first p (shape b v) s)) (R:derives G (second p (shape b v) s)) (D:derives G (Le (dom (shape b v) s) (p 0))) (I:derives G (Le i (rank p))) (A:derives G (Le a (rank p)))
 (SL:derives G (sel p (s 1) i (s 2) (s 4) a)) (SR:derives G (sel p (next (node (shape b v)) (s 1)) (next (node (shape b v)) i) (s 3) (s 5) a)):
 derives G (sel p (s 1) i (source (shape b v) s) (stamp (shape b v) s) a).
Proof.
 pose (k:=shape b v);pose (w:=slots k s i a);pose (vals:=fields G p k s i a P L R D I A);pose (root:=fun j=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ j P).
 pose proof (select_fee G p _ _ _ i a (root 1) (root 2) (root 3) I A) as fee.
 assert (sm:derives G (ArithmeticSelectedStampProgram.model (V p) (p 6) (Succ(limit(p 1))) (p 9))) by get M.
 destruct b,v.
 all:first [eapply (ArithmeticSelectedStampConstructors.install G (sr true true) (selpars p) w sm (fun j _=>vals j) fee)|eapply (ArithmeticSelectedStampConstructors.install G (sr true false) (selpars p) w sm (fun j _=>vals j) fee)|eapply (ArithmeticSelectedStampConstructors.install G (sr false false) (selpars p) w sm (fun j _=>vals j) fee)].
 all:first [apply eq_reflexivity|split;[exact SL|exact SR]].
Qed.
Theorem rebuild G p b v s (M:derives G (models p)) (SC:derives G (scope p (shape b v) s)) (C:derives G (Le (s 0) (p 2))) (G0:derives G (Le (grade (shape b v) s) (p 0))) (D:derives G (Le (dom (shape b v) s) (p 0))) (T:derives G (constraints (shape b v) s))
 (L:derives G (first p (shape b v) s)) (R:derives G (second p (shape b v) s)) (B:derives G (bound_body p b s)):
 derives G (row p (s 0) (s 1) (source (shape b v) s) (stamp (shape b v) s) (grade (shape b v) s) (flag (shape b v))).
Proof.
 pose (k:=shape b v);pose proof (ArithmeticUniformRankedNodes.rebuild G p b v s M SC C G0 D T L R) as z;pose proof (and_left _ _ _ z) as mark.
 apply and_intro;[exact mark|apply and_intro;[eapply and_right;exact z|]].
 pose (w:=slots k s Zero Zero);pose (vals:=fields G p k s Zero Zero mark L R D (zero G _) (zero G _));pose (root:=fun j=>ArithmeticRankedCompactRows.field G (pars p) _ _ _ _ _ _ j mark).
 pose proof (guard_fee G p _ _ _ (root 1) (root 2) (root 3)) as fee.
 assert (gm:derives G (ArithmeticGuardedStampProgram.model (V p) (p 9) (Succ(V p)) (p 10))) by get M.
 destruct b,v.
 all:first [eapply (ArithmeticGuardedStampConstructors.install G (V p) (p 9) (p 10) (gr true true) w gm (fun j _=>vals j) fee)|eapply (ArithmeticGuardedStampConstructors.install G (V p) (p 9) (p 10) (gr true false) w gm (fun j _=>vals j) fee)|eapply (ArithmeticGuardedStampConstructors.install G (V p) (p 9) (p 10) (gr false false) w gm (fun j _=>vals j) fee)].
 all:first [exact B|exact tt|split;[do 2 eapply and_right;exact L|do 2 eapply and_right;exact R]].
Qed.
End ArithmeticUniformLexicalNodes.
Print Assumptions ArithmeticUniformLexicalNodes.rebuild.
Print Assumptions ArithmeticUniformLexicalNodes.selected.
