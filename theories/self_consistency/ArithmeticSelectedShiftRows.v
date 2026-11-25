(** Store selected labels on an offset result using a numerical index bound.
    These clauses apply both inside the new interval and below the cutoff. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticRankedCompactRows ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankStampShiftFrame ArithmeticOffsetVariableProvenance ArithmeticOffsetShiftCoherenceOperations ArithmeticSelectedStampProgram ArithmeticSelectedStampCases ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame ArithmeticRankedSubstitutionNodeData ArithmeticBinaryConstructors ArithmeticCallBounds ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticFactTransport.
Module ArithmeticSelectedShiftRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticDiscreteOrder ArithmeticRankedCompactRows ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSelectedGapSyntax.ArithmeticSelectedGapSyntax ArithmeticSelectedGapStorage.ArithmeticSelectedGapStorage ArithmeticSelectedGapFrame.ArithmeticSelectedGapFrame ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation sortq:=ArithmeticSelectedStampProgram.SortLeaf.
Local Abbreviation varq:=ArithmeticSelectedStampProgram.VarLeaf.
Local Abbreviation fs:=(nat->term).
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Definition request G p r s k i u:=let t:=source r s in (
 derives G (Le i (scalar p)) * derives G (offset p k t u))%type.
Definition arity_field G p k t u (O:derives G (offset p k t u)) (a:nat):derives G (Le (nth a [k;p 7;t;u] Zero) (p 4)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Shift [k;p 7;t;u] a O). Defined.
Definition depth G p k n t u (N:derives G (Le n (p 0))) (O:derives G (offset p k t u)):derives G (Le (Add n (p 7)) (scalar p)).
Proof. eapply transitive;[|apply ArithmeticAdditionCancellation.extend_right];apply ArithmeticAdditionOrder.monotone;[exact N|exact (arity_field _ _ _ _ _ O 1)]. Defined.
Definition small G p k t u (O:derives G (offset p k t u)) (a:nat):derives G (Le (nth a [k;p 7;t;u] Zero) (scalar p)).
Proof. eapply transitive;[exact (arity_field _ _ _ _ _ O a)|apply oper]. Defined.
Definition low G p k t u i (C:derives G (Le (Succ i) k)) (O:derives G (offset p k t u)):derives G (Le i (scalar p)).
Proof. eapply transitive;[apply ArithmeticCallBounds.forget_successor;exact C|exact (small _ _ _ _ _ O 0)]. Defined.
Definition leaf_slots (p s:fs) i c v a:=match a with 0=>Add (s 1) (p 7)|1=>i|2=>p 8|3=>c|4=>v|7=>s 3|_=>Zero end.
Record source_row G p r (s:fs):=Row { tables0:tables G p; bound:forall i,i<arity r->derives G (Le (s i) (p 0));
 certified:derives G (entry p (s 0) (s 1) (source r s) (stamp r s) (grade r s) (flag r)) }.
Arguments tables0 {G p r s} _.
Arguments bound {G p r s} _.
Arguments certified {G p r s} _.
Definition sf G p r s (F:source_row G p r s) i:derives G (Le (nth i [s 0;s 1;source r s;stamp r s;grade r s;flag r] Zero) (scalar p)).
Proof. eapply transitive;[exact (ArithmeticRankedCompactRows.field _ p _ _ _ _ _ _ i (certified F))|apply old]. Defined.
Definition sl G p r s (F:source_row G p r s) i (a:i<arity r):derives G (Le (s i) (scalar p)).
Proof. eapply transitive;[exact (bound F i a)|apply old]. Defined.
Definition sort G p s k i u (F:source_row G p (Leaf false) s) (H:request G p (Leaf false) s k i u):derives G (target p (Leaf false) s i u).
Proof.
 destruct H as [ib O];pose proof (ArithmeticOffsetShiftCoherenceOperations.sort_value G (p 4) (p 5) (Succ(p 4)) (p 6) k (p 7) (s 2) u (shifted (tables0 F)) O) as E.
 eapply (at_result G p (s 1) i _ u _ (symmetry _ _ _ E)).
 pose proof (depth G p k (s 1) _ u (bound F 1 ltac:(cbn;lia)) O) as n.
 eapply (install G p sortq (leaf_slots p s i (s 2) Zero) (tables0 F));first [exact n|exact ib|apply wanted|exact (sf _ _ _ _ F 2)|apply zero|apply eq_reflexivity|exact tt|idtac].
 intros [|[|[|[|a]]]] e;cbn [leaf_slots];first [exact n|exact ib|apply wanted|exact (sl _ _ _ _ F 2 ltac:(cbn;lia))|cbn in e;lia].
Defined.
Definition variable G p s k i u o v c (F:source_row G p (Leaf true) s) (H:request G p (Leaf true) s k i u)
 (C:derives G (match o with Datatypes.Eq=>Eq (s 3) (p 8)|Lt=>Le (Succ v) i|Gt=>Le (Succ i) v end)) (E:derives G (Eq u (unary TVar c)))
 (N:derives G (ArithmeticCheckerFacts.fact (p 5) (Succ(p 4)) Natural [c;ArithmeticSelectedStampProgram.index_for o (leaf_slots p s i c v)])):derives G (target p (Leaf true) s i u).
Proof.
 destruct H as [ib O];eapply (at_result G p (s 1) i _ u _ (symmetry _ _ _ E)).
 pose proof (depth G p k (s 1) _ u (bound F 1 ltac:(cbn;lia)) O) as n.
 assert (raw:derives G (Le (unary TVar c) (scalar p))) by (eapply left_equality;[exact E|exact (small _ _ _ _ _ O 3)]).
 pose (v':=match o with Datatypes.Eq=>i|_=>v end).
 pose (add:=install G p (varq o) (leaf_slots p s i c v') (tables0 F)).
 destruct o;[eapply ArithmeticFactTransport.transport;[|apply add];[repeat split;first [apply symmetry;exact C|apply eq_reflexivity|exact tt]|..]|apply add|apply add];try exact n;try exact ib;try apply wanted;try exact raw;try exact (sf _ _ _ _ F 3);try apply eq_reflexivity;try (apply and_intro;[exact C|apply eq_reflexivity]);try exact N.
 all: intros [|[|[|[|[|[|[|[|a]]]]]]]] e;cbn [leaf_slots];first [exact n|exact ib|apply wanted|exact (numeral _ _ _ _ N 0)|exact (numeral _ _ _ _ N 1)|exact (sf _ _ _ _ F 3)|apply zero|cbn in e;lia].
Defined.
Definition kind (binding bit:bool):=if binding then ArithmeticSelectedStampProgram.Binder bit else ArithmeticSelectedStampProgram.AppNode.
Definition node_slots (p s:fs) binding bit i a b (j:nat):=match j with 0=>Add (s 1) (p 7)|1=>i|2=>p 8|3=>a|4=>b|5=>s 4|6=>s 5|7=>grade (shape binding bit) s|8=>s 10|_=>Zero end.
Definition node_row G p binding bit s k i u a b (F:source_row G p (shape binding bit) s) (H:request G p (shape binding bit) s k i u)
 (E:derives G (Eq u (binary (tag(node(shape binding bit))) a b))) (L:derives G (offset p k (s 2) a)) (R:derives G (offset p (next (node(shape binding bit)) k) (s 3) b))
 (lc:derives G (out p (s 1) i a (s 4))) (rc:derives G (out p (next (node(shape binding bit)) (s 1)) (next (node(shape binding bit)) i) b (s 5))):derives G (target p (shape binding bit) s i u).
Proof.
 destruct H as [ib O];set (r:=shape binding bit);set (q:=node r);fold r q in F,O,E,R,lc,rc|-*.
 eapply (at_result G p (s 1) i _ u _ (symmetry _ _ _ E)).
 assert (n:derives G (Le (Add (s 1) (p 7)) (scalar p))) by (eapply depth;[apply (bound F 1);unfold r;destruct binding,bit;cbn;lia|exact O]).
 pose (field:=sf _ _ _ _ F).
 assert (raw:derives G (Le (binary (tag q) a b) (scalar p))) by (eapply left_equality;[exact E|exact (small _ _ _ _ _ O 3)]).
 assert (loc:forall z,z<ArithmeticSelectedStampCases.arity (kind binding bit)->derives G (Le (node_slots p s binding bit i a b z) (scalar p))).
 { intros [|[|[|[|[|[|[|[|[|z]]]]]]]]] e;cbn [node_slots];first [exact n|exact ib|apply wanted|exact (small _ _ _ _ _ L 3)|exact (small _ _ _ _ _ R 3)|exact (field 4)|apply zero|eapply (sl _ _ _ _ F);unfold r;destruct binding,bit;cbn;lia]. }
 pose proof (install G p (kind binding bit) (node_slots p s binding bit i a b) (tables0 F) loc n ib (wanted G p)) as add.
 unfold q,r in *;destruct binding,bit;apply add;first [exact raw|exact (field 3)|apply eq_reflexivity|split;[exact lc|]].
 all: first [exact rc|eapply ArithmeticFactTransport.transport;[|exact rc];repeat split;first [apply ArithmeticSuccessorDeductions.left_successor|apply eq_reflexivity|exact tt]].
Qed.
End ArithmeticSelectedShiftRows.
Print Assumptions ArithmeticSelectedShiftRows.node_row.
