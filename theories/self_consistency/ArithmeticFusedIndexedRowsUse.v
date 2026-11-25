(** Introduction and specialization at the actual compact substitution. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticAdditionCancellation
 ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticCheckerFacts
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureEntry ArithmeticTypedEnvironmentSyntax ArithmeticFusedIndexedRows.
Module ArithmeticFusedIndexedRowsUse.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFusedIndexedRows.ArithmeticFusedIndexedRows.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation out:=ArithmeticFusedFutureEntry.readout.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Definition inputs (G:list formula) O p k C e d t A h n D E u B:Type:=
 derives G (Le d (T.carrier O))->derives G (Le (Add (T.carrier O) e) (Add d h))->
 derives G (Le h (R.Q.amount (R.core p)))->derives G (L.state (R.core p) (R.seed p) (Add (R.initial p) d) n D)->
 derives G (J.environment O (R.worker p) (out (R.core p)) (K.worker_bound (R.worker p)) Zero k C n D E)->
 derives G (X.slots O (R.worker p) (R.world p h) (R.seed p) (top O p) k C n D E)->
 derives G (run (R.worker p) Zero n E t u)->derives G (run (R.worker p) Zero n E A B)->
 derives G (ty (out (R.core p)) n D u B)->derives G (X.result (R.world p e) (R.seed p) (Add (R.initial p) d) n D u B).
Definition introduce G O p k C e d t A
 (prove:forall H f,mv G H f->forall h n D E u B, inputs H (K.rename_parameters f O) (R.map (rn f) p)
 (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f A) h n D E u B):
 derives G (spec O p k C e d t A).
Proof.
 unfold spec;apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;do 9 apply imp_intro.
 eapply (prove _ (fun j:nat=>6+j) _ (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0));
 repeat first [apply here|apply under].
 Unshelve. intros z hz;do 9 apply under;apply push;exact hz.
Defined.

Definition use G O p k C e d t A (row:derives G (spec O p k C e d t A)):forall h n D E u B,
 inputs G O p k C e d t A h n D E u B.
Proof.
 intros h n D E u B bd space reach state env slots subj class typed0.
 pose (a:=fun i=>match i with 0=>B|1=>u|2=>E|3=>D|4=>n|_=>h end).
 assert (fit:forall i,i<6->derives G (Le (a i) (box p))).
 { intros [|[|[|[|[|[|i]]]]]] hi;cbn [a];try lia;unfold box.
   6: eapply transitive;[exact reach|apply ArithmeticAdditionCancellation.extend_right].
   all: eapply transitive;[|apply ArithmeticDigitBounds.extend_left];unfold R.limit,R.C.box.
   all: eapply transitive;[apply ArithmeticDiscreteOrder.reflects|].
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 3 typed0).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 2 typed0).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [Zero;n;E;t;u] 2 subj).
   - apply ArithmeticAdditionCancellation.extend_right.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 1 typed0).
   - apply ArithmeticDigitBounds.extend_left.
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [n;D;u;B] 0 typed0).
   - apply ArithmeticDigitBounds.extend_left. }
 pose proof (ArithmeticUniversalBlocks.assigned 6 G _ _ a fit row) as take.
 rewrite point_sub,K.parameters_assign,R.map_comp,!ArithmeticLocalAssignments.assign_up in take.
 assert (same:R.map (fun x=>subst_term (ArithmeticLocalAssignments.assign 6 a) (up 6 x)) p=p).
 { rewrite <-(R.map_id p) at 2;apply R.map_ext,ArithmeticLocalAssignments.assign_up. }
 change (derives G (point O (R.map (fun x=>subst_term (ArithmeticLocalAssignments.assign 6 a) (up 6 x)) p) k C e d t A h n D E u B)) in take.
 rewrite same in take;unfold point in take.
 repeat match type of take with derives _ (Imp ?a _) => match goal with z:derives G a |- _ =>
 let next:=fresh in pose proof (imp_elim _ _ _ take z) as next;clear take;rename next into take end end.
 exact take.
Defined.
End ArithmeticFusedIndexedRowsUse.
Print Assumptions ArithmeticFusedIndexedRowsUse.use.
