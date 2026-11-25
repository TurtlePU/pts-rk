(** The three possible residuals of an actual application source in the
    stable table, with original arguments and the actual beta substitution. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticTreeDeductions ArithmeticFactTransport
 ArithmeticFusedSymbolicHeadStore ArithmeticFusedSymbolicHeadOperations ArithmeticFusedSymbolicHeadResidual ArithmeticGuardedSubstitutionSweep
 ArithmeticSuperdevelopmentSubstitutionCases ArithmeticSuperdevelopmentTriangleNode ArithmeticSuperdevelopmentBinder ArithmeticWorkerBodyParallelProgram ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicHeadAppView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation rn:=rename_term. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation pRen:=ArithmeticFusedSymbolicHeadStore.ren.
Local Abbreviation ready:=ArithmeticFusedSymbolicHeadStore.ready. Local Abbreviation step:=ArithmeticFusedSymbolicHeadStore.step. Local Abbreviation after:=ArithmeticFusedSymbolicHeadResidual.result.
Local Abbreviation raw:=ArithmeticGuardedSubstitutionSweep.raw. Local Abbreviation lam:=(binary TLam). Local Abbreviation app:=(binary TApp).
Definition output G p n c u x X (eq:derives G (Eq x X))(h:derives G (after p n c u x)):derives G (after p n c u X).
Proof.
 eapply (ArithmeticFusedSymbolicHeadResidual.cases G p n c u x _ h);[intros J f m s|intros J f y m w s];rewrite ArithmeticFusedSymbolicHeadResidual.result_ren.
 - apply ArithmeticFusedSymbolicHeadResidual.skip;eapply ArithmeticSuperdevelopmentTriangleNode.output;[exact (m _ eq)|exact s].
 - unshelve eapply (ArithmeticFusedSymbolicHeadResidual.take _ _ _ _ _ _ _ _ s).
   eapply ArithmeticFactTransport.transport;[|exact w];repeat split;first [apply eq_reflexivity|exact (m _ eq)].
Defined.
Definition params (p:nat->term)i:=match i with 0=>p 0|1=>p 4|2=>p 3|_=>Succ(p 1) end.
Theorem eliminate G b p n f a x Z (M:derives G (ready b p))(whole:derives G (step p n (app f a)x))
 (id:forall J g,ext G J g->derives J (Eq (app(rn g f)(rn g a))(rn g x))->derives J (rename_formula g Z))
 (keep:forall J g,ext G J g->forall F A,derives J (Eq(app F A)(rn g x))->derives J (step (pRen g p)(rn g n)(rn g f)F)->
   derives J (step (pRen g p)(rn g n)(rn g a)A)->derives J (rename_formula g Z))
 (fire:forall J g,ext G J g->forall C D A,derives J (step (pRen g p)(rn g n)(rn g f)(lam C D))->
   derives J (step (pRen g p)(rn g n)(rn g a)A)->derives J (raw (rn g(p 1))(rn g(p 3))D A (rn g x))->derives J (rename_formula g Z)):derives G Z.
Proof.
 eapply (ArithmeticSuperdevelopmentSubstitutionCases.invert G (params p) n (app f a)x Z (and_left _ _ _ (and_right _ _ _ M)) whole).
 intros J g m k s bounds en et ex facts;rewrite binary_rename in et;destruct k.
 - apply (id J g m);eapply transitivity;[apply symmetry;exact et|exact ex].
 - apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate.
 - apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|exact et];discriminate.
 - destruct facts as [left [right _]];eapply (keep J g m (s 3)(s 4));[exact ex| |].
   + eapply (ArithmeticFactTransport.transport _ _ _ Context [s 0;s 1;s 3]);[|exact left].
     repeat split;first [apply eq_reflexivity|exact en|eapply binary_first;exact et].
   + eapply (ArithmeticFactTransport.transport _ _ _ Context [s 0;s 2;s 4]);[|exact right].
     repeat split;first [apply eq_reflexivity|exact en|eapply binary_second;exact et].
 - destruct facts as [left [right sub]];eapply (fire J g m (s 3)(s 4)(s 5)).
   + eapply (ArithmeticFactTransport.transport _ _ _ Context [s 0;s 1;lam (s 3)(s 4)]);[|exact left].
     repeat split;first [apply eq_reflexivity|exact en|eapply binary_first;exact et].
   + eapply (ArithmeticFactTransport.transport _ _ _ Context [s 0;s 2;s 5]);[|exact right].
     repeat split;first [apply eq_reflexivity|exact en|eapply binary_second;exact et].
   + eapply (ArithmeticFactTransport.transport _ _ _ Substitute [Zero;s 5;s 4;s 6]);[|exact sub].
     repeat split;first [apply eq_reflexivity|exact ex].
Qed.
Definition lambda G b p n A B x Z (M:derives G (ready b p))(op:derives G (step p n (lam A B)x))
 (go:forall J f,ext G J f->forall C D,derives J (Eq (rn f x)(lam C D))->derives J (step (pRen f p)(rn f n)(lam (rn f A)(rn f B))(lam C D))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticSuperdevelopmentBinder.actual G true (p 0)(p 3)(Succ(p 1))(p 4)n A B x Z (and_left _ _ _ (and_right _ _ _ M)) op).
 intros J f m C D shape _ _;apply (go J f m C D shape);eapply ArithmeticSuperdevelopmentTriangleNode.output;[exact shape|].
 pose proof (m _ op) as h;rewrite ArithmeticFusedSymbolicHeadOperations.step_ren,binary_rename in h;exact h.
Qed.
End ArithmeticFusedSymbolicHeadAppView.
Print Assumptions ArithmeticFusedSymbolicHeadAppView.eliminate.
Print Assumptions ArithmeticFusedSymbolicHeadAppView.lambda.
