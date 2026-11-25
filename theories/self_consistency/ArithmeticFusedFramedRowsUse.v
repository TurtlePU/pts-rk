(** Use the same fifteen fields as the original rank-zero frame and
    specialize its observation to the worker's actual subject and type. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticDiscreteOrder ArithmeticCheckerFacts
 ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFramedRows.
Module ArithmeticFusedFramedRowsUse.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Local Abbreviation rn:=rename_term. Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation norm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Definition fields G F0 p k C e d t T (make:forall H f,move G H f->forall v,
 (forall i,i<15->derives H (Le (v i) (rn f (F.box F0))))->
 derives H (F.state (F.rename_family f F0) v (rn f k) (rn f C))->
 derives H (norm (F.terminal (F.rename_family f F0)) (rn f k) (rn f t))->
 derives H (outputs (F.rename_family f F0) (R.map (rn f) p) (rn f k) (rn f C) (rn f e) (rn f d) (rn f t) (rn f T)
 (v 12) (v 13) (v 14))):derives G (spec F0 p k C e d t T).
Proof.
 unfold spec;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 eapply (make _ (fun i:nat=>15+i) _ Var);[intros i bi;do 2 apply under;apply ArithmeticClauseAssignments.variable_bound,bi|
 apply under,here|apply here].
 Unshelve. intros z hz;do 2 apply under;apply push;exact hz.
Defined.
Definition actual G F0 p k C e d t T n D E (make:forall H f,move G H f->forall h u V,
 derives H (point (F.rename_family f F0) (R.map (rn f) p) (rn f k) (rn f C) (rn f e)
 (rn f d) (rn f t) (rn f T) (rn f n) (rn f D) (rn f E) h u V)):
 derives G (outputs F0 p k C e d t T n D E).
Proof.
 unfold outputs;apply ArithmeticBoundedQuantifierBlocks.introduce.
 eapply (make _ (fun i:nat=>3+i));intros z hz;apply push;exact hz.
Defined.
Definition use G F0 p v k C e d t T h u V (fits:forall i,i<15->derives G (Le (v i) (F.box F0)))
 (row:derives G (spec F0 p k C e d t T)) (st:derives G (F.state F0 v k C))
 (nf:derives G (norm (F.terminal F0) k t)) (reach:derives G (Le h (R.Q.amount (R.core p))))
 (typed:derives G (ty (F.destination F0) (v 12) (v 13) u V)):
 derives G (point F0 p k C e d t T (v 12) (v 13) (v 14) h u V).
Proof.
 pose proof (ArithmeticUniversalBlocks.assigned 15 G _ _ v fits row) as rr.
 rewrite response_sub,F.family_assign,R.map_comp,!ArithmeticLocalAssignments.assign_up in rr.
 assert (cancel:forall z a,R.map (fun x=>subst_term (ArithmeticLocalAssignments.assign z a) (up z x)) p=p).
 { intros z a;rewrite <-(R.map_id p) at 2;apply R.map_ext,ArithmeticLocalAssignments.assign_up. }
 change (derives G (response F0 (R.map (fun x=>subst_term (ArithmeticLocalAssignments.assign 15 v) (up 15 x)) p) v k C e d t T)) in rr.
 rewrite cancel in rr.
 pose proof (imp_elim _ _ _ (imp_elim _ _ _ rr st) nf) as out.
 pose (a:=fun i:nat=>match i with 0=>V|1=>u|_=>h end).
 assert (fit:forall i,i<3->derives G (Le (a i) (box F0 p))).
 { intros [|[|[|i]]] bi;try lia;cbn [a];unfold box.
   3: eapply transitive;[exact reach|apply ArithmeticAdditionCancellation.extend_right].
   all: eapply transitive;[apply ArithmeticDiscreteOrder.reflects|apply ArithmeticDigitBounds.extend_left].
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [v 12;v 13;u;V] 3 typed).
   - exact (ArithmeticCheckerFacts.field_bound _ _ _ _ [v 12;v 13;u;V] 2 typed). }
 pose proof (ArithmeticUniversalBlocks.assigned 3 G _ _ a fit out) as take.
 rewrite point_sub,F.family_assign,R.map_comp,!ArithmeticLocalAssignments.assign_up in take.
 change (derives G (point F0 (R.map (fun x=>subst_term (ArithmeticLocalAssignments.assign 3 a) (up 3 x)) p)
 k C e d t T (v 12) (v 13) (v 14) h u V)) in take.
 rewrite cancel in take;exact take.
Defined.
End ArithmeticFusedFramedRowsUse.
Print Assumptions ArithmeticFusedFramedRowsUse.use.
