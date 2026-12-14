(** Instantiate strict remembered rows at the actual fifteen fields. For an
    open codomain the three derived fields come from the selected child. *)
From Stdlib Require Import Lists.List Arith.Compare_dec Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormal ArithmeticTypedEnvironmentSyntax ArithmeticFusedZeroFrameSyntax
 ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameLift ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroStructuralInputs
 ArithmeticFusedIndexedFormationChildren ArithmeticFusedFramedRows ArithmeticFusedFramedRowsUse.
Module ArithmeticFusedIndexedFormationRows.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module F:=ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax.
Module B:=ArithmeticFusedZeroFrameBounds.ArithmeticFusedZeroFrameBounds.
Module I:=ArithmeticFusedZeroStructuralInputs.ArithmeticFusedZeroStructuralInputs.
Module R:=ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Module P:=R.R. Module X:=R.B.X. Module L:=ArithmeticFusedZeroFrameLift.ArithmeticFusedZeroFrameLift.
Module M:=ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves.
Local Abbreviation ext:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation N F0:=(R.B.T.carrier (F.origin F0)).
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let o:=constr:(and_right _ _ _ h) in field o].
Definition bounds G F0 (z:nat->term) k C A n D E X0
 (bs:forall i,i<13->derives G (Le (z i) (F.box F0))) (ch:derives G (L.at_child F0 z k C A n D E X0))
 (cap:derives G (Le (B.data F0) (F.box F0))):forall i,i<15->derives G (Le (L.child z n D X0 i) (F.box F0)).
Proof.
 pose (v:=L.child z n D X0). pose proof (and_left _ _ _ ch) as st.
 intros i hi;change (derives G (Le (v i) (F.box F0)));destruct (lt_dec i 12) as [small|big].
 - replace (v i) with (z i);[apply bs;lia|]. destruct i as [|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]];try lia;reflexivity.
 - pose proof (B.local_worker G F0 v _ _ st) as bw.
   destruct i as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]];try lia;refine (transitive _ _ _ _ _ cap).
   + exact (B.target_scope_bound G F0 v _ _ st).
   + exact (B.target_context_bound G F0 v _ _ st).
   + eapply transitive;[|exact bw];apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _
      (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvScope) [v 12;Succ k;v 14] 2 (and_left _ _ _ (B.environment _ _ v _ _ st))).
Defined.
Definition image_normal G F0 v k C t u (ready:M.ready G F0) (st:derives G (F.state F0 v k C))
 (run:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) t u)):
 derives G (norm (F.terminal F0) (v 12) u).
Proof.
 eapply ArithmeticHereditaryNormal.replace_normal;[exact (ready M.terminal_model)|exact run|].
 exact (and_right _ _ _ (B.terminal_environment _ _ _ _ _ st (ready M.terminal_model) (M.terminal_cover _ _ _ _ _ ready st))).
Defined.
Definition observe G F0 p v k C t T u V e d h
 (bs:forall i,i<15->derives G (Le (v i) (F.box F0))) (st:derives G (F.state F0 v k C))
 (row:derives G (R.spec F0 p k C e d t T)) (nf:derives G (norm (F.terminal F0) k t))
 (depth:derives G (Le d (N F0))) (paid:derives G (Le (Add (N F0) e) (Add d h))) (span:derives G (Le h (P.Q.amount (P.core p))))
 (look:derives G (R.B.L.state (P.core p) (P.seed p) (Add (P.initial p) d) (v 12) (v 13)))
 (slots:derives G (X.slots (F.origin F0) (F.terminal F0) (P.world p h) (P.seed p) (R.B.top (F.origin F0) p) k C (v 12) (v 13) (v 14)))
 (subj:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) t u)) (cl:derives G (replaced (F.terminal F0) Zero (v 12) (v 14) T V))
 (high:derives G (typing (F.destination F0) (v 12) (v 13) u V)):
 derives G (X.result (P.world p e) (P.seed p) (Add (P.initial p) d) (v 12) (v 13) u V).
Proof.
 pose proof (ArithmeticFusedFramedRowsUse.use G F0 p v k C e d t T h u V bs row st nf span high) as call.
 unfold R.point in call. exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ call depth) paid) span) look) slots) subj) cl) high).
Defined.
End ArithmeticFusedIndexedFormationRows.
Print Assumptions ArithmeticFusedIndexedFormationRows.observe.
