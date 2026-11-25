(** The selected source history stores its starting term at its highest
    index. Expose the first greedy pass and reconstruct the shorter history
    on the same pass table, with its original terminal digit. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions
 ArithmeticBoundedDigitSubstitution ArithmeticNormalHistorySyntax ArithmeticNormalHistoryTraversal
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelHistoryInvariantSyntax
 ArithmeticParallelHistoryInvariant ArithmeticLambdaWorkerProfile ArithmeticGuardedArgumentEndpoint
 ArithmeticTypedSourceParallelContractum ArithmeticFusedZeroFrameWitnesses ArithmeticSourceModelWitnesses ArithmeticFusedZeroFrameProvider ArithmeticDomainSyntax.
Module ArithmeticGuardedSweepRemainder.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation pass:=ArithmeticParallelPassObservation.actual.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation prefix:=ArithmeticLambdaWorkerProfile.prefix.
Local Abbreviation contracted:=ArithmeticParallelPassViewSyntax.contracted. Local Abbreviation next:=ArithmeticTypedSourceParallelContractum.next.
Definition first G q n x z r k L goal (positive:derives G (Eq r (Succ k))) (rows:derives G (hist (q 0)(q 5)n x z r L))
 (use:forall J f,mv G J f->forall y,derives J (pass (ren f q)(rn f n)(rn f x)y)->
   derives J (prefix (rn f(q 0))(rn f(q 5))(rn f n)y(rn f z)(rn f k))->derives J (rename_formula f goal)):
 derives G goal.
Proof.
 pose (cfg:=ArithmeticParallelHistoryInvariantSyntax.Config (q 0)(q 5)n L r z (ArithmeticParallelHistoryInvariantSyntax.Pinned z)).
 pose (hd:=ArithmeticNormalHistorySyntax.last _ _ _ _ _ _ _ _ rows).
 pose (digits:=ArithmeticNormalHistorySyntax.trace_rows _ _ _ _ _ _ _ _ rows).
 pose (end0:=ArithmeticNormalHistorySyntax.initial _ _ _ _ _ _ _ _ rows).
 assert (room:derives G (Le k r)) by (eapply right_equality;[apply symmetry;exact positive|apply successor_right,reflexive]).
 pose (low:=ArithmeticNormalHistoryTraversal.shorten _ _ _ _ _ _ _ room digits).
 pose (cap:=transitive _ _ _ _ room (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ rows)).
 eapply (ArithmeticParallelHistoryInvariant.open_previous G cfg k x);[eapply right_equality;[apply symmetry;exact positive|apply reflexive]|exact digits|
 exact (ArithmeticNormalHistoryTraversal.digit_index _ _ _ _ _ _ positive hd)|].
 intros J f move y digit edge;apply (use J f move y);[exact edge|].
 eapply ArithmeticLambdaWorkerProfile.trim;[exact (move _ cap)| |exact digit|].
 - pose proof (move _ end0) as e;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in e;exact e.
 - pose proof (move _ low) as e;rewrite ArithmeticNormalHistorySyntax.rows_rename in e;exact e.
Defined.
Definition from_prefix G q n x z r k goal (positive:derives G (Eq r (Succ k))) (p:derives G (prefix (q 0)(q 5)n x z r))
 (use:forall J f,mv G J f->forall y,derives J (pass (ren f q)(rn f n)(rn f x)y)->
   derives J (prefix (rn f(q 0))(rn f(q 5))(rn f n)y(rn f z)(rn f k))->derives J (rename_formula f goal)):
 derives G goal.
Proof.
 eapply ex_elim;[exact p|];unfold shift_formula.
 eapply (first _ (ren S q) (shift_term n)(shift_term x)(shift_term z)(shift_term r)(shift_term k)(Var 0));
 [apply under;exact (renaming _ _ S positive)|eapply and_right;apply here|].
 intros J f move y edge rest;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use J (fun i=>f(S i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ (ArithmeticSourceModelWitnesses.under_binder _ _) move) y);
 [unfold pass,ArithmeticParallelPassObservation.actual,ren,shift_term in edge|-*;rewrite !ArithmeticEquality.rename_term_comp in edge;exact edge|unfold ren,shift_term in rest;rewrite !ArithmeticEquality.rename_term_comp in rest;exact rest].
Defined.
Definition selected G q n t U L r k z goal (positive:derives G (Eq r (Succ k)))(run:derives G (next q n t U L r z))
 (use:forall J f,mv G J f->forall x y,derives J (contracted (ren f q)(rn f t)(rn f U)x)->
  derives J (pass (ren f q)(rn f n)x y)->derives J (prefix (rn f(q 0))(rn f(q 5))(rn f n)y(rn f z)(rn f k))->
  derives J (rename_formula f goal)):derives G goal.
Proof.
 eapply ArithmeticGuardedArgumentEndpoint.open_next;[exact run|];intros J f x move data.
 eapply (from_prefix J (ren f q)(rn f n)x(rn f z)(rn f r)(rn f k));
 [exact (move _ positive)|eapply and_right;eapply and_right;exact data|].
 intros C g more y edge rest;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (raw:=and_left _ _ _ (and_right _ _ _ data)). pose proof (more _ raw) as raw1;rewrite ArithmeticParallelPassViewSyntax.contracted_rename in raw1.
 apply (use C (fun i=>g(f i)) (ArithmeticFusedZeroFrameProvider.compose _ _ _ _ _ move more) (rn g x)y).
 - unfold contracted,ArithmeticParallelPassViewSyntax.contracted,ren in raw1|-*;rewrite !ArithmeticEquality.rename_term_comp in raw1;exact raw1.
 - unfold pass,ArithmeticParallelPassObservation.actual,ren in edge|-*;rewrite !ArithmeticEquality.rename_term_comp in edge;exact edge.
 - unfold ren in rest;rewrite !ArithmeticEquality.rename_term_comp in rest;exact rest.
Defined.
End ArithmeticGuardedSweepRemainder.
Print Assumptions ArithmeticGuardedSweepRemainder.selected.
