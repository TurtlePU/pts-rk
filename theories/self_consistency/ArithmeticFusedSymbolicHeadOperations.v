(** Rebuild residual application and beta rows in the fixed observer.
    Temporary rows may exceed its query bound. Restriction uses the
    original weak-path source, independently of the temporary output. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticWorkerBodyParallelProgram
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuperdevelopment ArithmeticSuperdevelopmentPass ArithmeticSuperdevelopmentComparisonTables
 ArithmeticFusedSymbolicHeadStore ArithmeticProjectedRawInput ArithmeticModelCarrier ArithmeticGuardedSubstitutionSweep ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicHeadOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pRen:=ArithmeticFusedSymbolicHeadStore.ren.
Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass. Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation graph:=ArithmeticSuperdevelopment.model. Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw.
Lemma step_ren p n t u f:rename_formula f (step p n t u)=step (pRen f p)(rn f n)(rn f t)(rn f u).
Proof. apply ArithmeticWorkerBodyParallelProgram.pass_rename. Qed.
Definition promote G b p V H n t u (M:derives G (ready b p))(m:derives G (graph V (p 3)(Succ(p 1))H))(inc:derives G (Le(p 0)V))(e:derives G (step p n t u)):
 derives G (pass V H n t u).
Proof.
 pose (mr:=and_left _ _ _ M);pose (mh:=and_left _ _ _ (and_right _ _ _ M)).
 exact (ArithmeticSuperdevelopmentPass.lift G (p 0)V (p 3)(Succ(p 1))(p 3)(Succ(p 1))(p 4) H n t u inc (reflexive _ _)
 (ArithmeticModelCarrier.original_included _ _ _ _ _ (reflexive _ _)mr mr) mh m e).
Defined.
Definition construct G b p n t u (M:derives G (ready b p))(width:derives G (Le(Add n t)b))(st:sc G n t)
 (make:forall J f V H,ext G J f->derives J (ready (rn f b)(pRen f p))->derives J (graph V (rn f(p 3))(Succ(rn f(p 1)))H)->
 derives J (Le(rn f(p 0))V)->derives J (Le(query (rn f n)(rn f t)(rn f u))V)->derives J (pass V H (rn f n)(rn f t)(rn f u))):
 derives G (step p n t u).
Proof.
 pose (V:=Add (p 0)(query n t u));eapply (ArithmeticSuperdevelopmentComparisonTables.super_table G V (p 3)(Succ(p 1)));intros J f H m mh.
 rewrite step_ren;pose proof (m _ M) as mm;rewrite ArithmeticFusedSymbolicHeadStore.ready_ren in mm.
 pose (inc:=m _ (ArithmeticAdditionCancellation.extend_right G (p 0)(query n t u))).
 pose proof (m _ (ArithmeticDigitBounds.extend_left G (p 0)(query n t u))) as room;cbn [rename_formula] in room.
 unfold query in room;rewrite ArithmeticCallSyntax.invoke_rename in room.
 eapply (ArithmeticFusedSymbolicHeadStore.restrict J (rn f b)(pRen f p)(rn f V)(rn f(p 1))(rn f(p 3))H (rn f n)(rn f t)(rn f u) mm
 (and_left _ _ _ mm) mh (m _ width)(ArithmeticProjectedRawInput.scoped_up _ _ _ _ _ m st)(make J f (rn f V)H m mm mh inc room)).
Defined.
Theorem reflexive G b p n t (M:derives G (ready b p))(width:derives G (Le(Add n t)b))(st:sc G n t):derives G (step p n t t).
Proof. eapply (construct _ _ _ _ _ _ M width st);intros J f V H m mm mh inc fit;exact (ArithmeticSuperdevelopment.refl _ _ _ _ _ _ _ mh fit). Qed.
Theorem application G b p n f x g y (M:derives G (ready b p))(width:derives G (Le(Add n (app f x))b))(st:sc G n (app f x))
 (operator:derives G (step p n f g))(arg:derives G (step p n x y)):derives G (step p n (app f x)(app g y)).
Proof.
 eapply (construct _ _ _ _ _ _ M width st);intros J h V H m mm mh inc fit;rewrite !binary_rename in fit|-*.
 pose proof (m _ operator) as pp;rewrite step_ren in pp;pose proof (m _ arg) as aa;rewrite step_ren in aa.
 exact (ArithmeticSuperdevelopment.application J _ _ _ _ _ _ _ _ _ mh (promote _ _ _ _ _ _ _ _ mm mh inc pp)(promote _ _ _ _ _ _ _ _ mm mh inc aa) fit).
Qed.
Theorem contract G b p n f x A v y u (M:derives G (ready b p))(width:derives G (Le(Add n (app f x))b))(st:sc G n (app f x))
 (operator:derives G (step p n f (lam A v)))(arg:derives G (step p n x y))(sub:derives G (raw (p 1)(p 3)v y u)):
 derives G (step p n (app f x)u).
Proof.
 eapply (construct _ _ _ _ _ _ M width st);intros J h V H m mm mh inc fit;rewrite binary_rename in fit|-*.
 pose proof (m _ operator) as pp;rewrite step_ren,binary_rename in pp;pose proof (m _ arg) as aa;rewrite step_ren in aa.
 pose proof (m _ sub) as rr;rewrite ArithmeticGuardedSubstitutionSweep.raw_ren in rr.
 exact (ArithmeticSuperdevelopment.beta J _ _ _ _ _ _ _ _ _ _ _ mh (promote _ _ _ _ _ _ _ _ mm mh inc pp)(promote _ _ _ _ _ _ _ _ mm mh inc aa) rr fit).
Qed.
End ArithmeticFusedSymbolicHeadOperations.
Print Assumptions ArithmeticFusedSymbolicHeadOperations.reflexive.
Print Assumptions ArithmeticFusedSymbolicHeadOperations.application.
Print Assumptions ArithmeticFusedSymbolicHeadOperations.contract.
