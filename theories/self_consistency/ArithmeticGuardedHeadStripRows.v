(** Cons and identity for residual head paths in fixed finite tables.
    A surviving weak-head step reuses its original certificate. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticFactTransport
 ArithmeticHeadPathProgram ArithmeticStandardBounds ArithmeticWorkerBodyParallelProgram ArithmeticGuardedHeadStripSyntax ArithmeticParallelPassObservation ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedHeadStripRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation hp:=ArithmeticHeadPathProgram.fact.
Local Abbreviation dev:=ArithmeticWorkerBodyParallelProgram.pass. Local Abbreviation result:=ArithmeticGuardedHeadStripSyntax.result.
Local Abbreviation box:=ArithmeticGuardedHeadStripSyntax.box. Local Abbreviation hm:=ArithmeticHeadPathProgram.model.
Definition weak V N n t c u:=fact N (Succ V)(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.WeakTarget)[n;t;c;u].
Definition tables (p:nat->term):=And (hm (p 0)(p 7)(Succ(p 6))(p 1))(And (hm (p 4)(p 9)(Succ(p 8))(p 5))(Le (ArithmeticStandardBounds.limit (box p))(p 4))).
Lemma tables_ren p f:rename_formula f(tables p)=tables(ren f p).
Proof. unfold tables,box;cbn [rename_formula];rewrite !ArithmeticHeadPathProgram.model_rename,ArithmeticStandardBounds.limit_rename;reflexivity. Qed.
Definition restore G p n t k u x (M:derives G (tables p))(h:derives G (hp (p 0)(p 1)n t k u))(d:derives G (dev (p 2)(p 3)n t x))(same:derives G (Eq t u)):derives G (result p n u x k).
Proof.
 assert (tail:derives G (dev (p 2)(p 3)n u x)) by (eapply ArithmeticFactTransport.transport;[|exact d];repeat first [split|apply eq_reflexivity|exact same|exact tt]).
 pose (fits:=ArithmeticGuardedHeadStripSyntax.fit G p n t k u x h d).
 eapply (ArithmeticGuardedHeadStripSyntax.pack G p n u x k Zero x);[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 2 h)|apply zero|exact tail|].
 eapply ArithmeticHeadPathProgram.identity;[eapply and_left;eapply and_right;exact M|eapply ArithmeticStandardBounds.head_bound;[do 2 eapply and_right;exact M|exact (fits 1 ltac:(auto with arith))|exact (fits 4 ltac:(auto with arith))|apply zero|exact (fits 4 ltac:(auto with arith))]].
Qed.
Definition weaken G p n t k u x i (M:derives G (hp (p 0)(p 1)n t k u))(small:derives G (Le i k))(tail:derives G (result p n u x i)):derives G (result p n u x k).
Proof.
 eapply (ArithmeticGuardedHeadStripSyntax.open_result _ _ _ _ _ _ _ tail);intros J g move j y row;rewrite ArithmeticGuardedHeadStripSyntax.result_ren.
 pose proof (move _ M) as h;rewrite ArithmeticHeadPathProgram.fact_rename in h.
 eapply (ArithmeticGuardedHeadStripSyntax.pack J (ren g p) _ _ _ _ j y);[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 2 h)|eapply transitive;[eapply and_left;exact row|exact (move _ small)]|eapply and_left;eapply and_right;exact row|do 2 eapply and_right;exact row].
Qed.
Definition prepend G p n t k u x i v c (M:derives G (tables p))(h:derives G (hp (p 0)(p 1)n t k u))(dv:derives G (dev (p 2)(p 3)n t x))
 (cert:derives G (Le c (p 0)))(price:derives G (Le (Succ i)k))(step:derives G (weak (p 8)(p 9)n x c v))(tail:derives G (result p n u v i)):derives G (result p n u x k).
Proof.
 eapply (ArithmeticGuardedHeadStripSyntax.open_result _ _ _ _ _ _ _ tail);intros J g move j y row;rewrite ArithmeticGuardedHeadStripSyntax.result_ren.
 pose proof (move _ h) as hh;rewrite ArithmeticHeadPathProgram.fact_rename in hh.
 pose proof (move _ dv) as dd;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in dd.
 pose proof (move _ step) as st;unfold weak in st;rewrite fact_rename in st.
 pose proof (move _ M) as m0;rewrite tables_ren in m0. pose (room:=and_right _ _ _ (and_right _ _ _ m0)).
 pose (last:=and_left _ _ _ (and_right _ _ _ row)). pose (path:=and_right _ _ _ (and_right _ _ _ row)).
 pose (fit:=ArithmeticGuardedHeadStripSyntax.fit J (ren g p) _ _ _ _ _ hh dd).
 assert (cost:derives J (Le (Succ j)(rn g k))) by (eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;eapply and_left;exact row|exact (move _ price)]).
 pose (upper:=ArithmeticStandardBounds.source_cover _ _ _ room).
 eapply (ArithmeticGuardedHeadStripSyntax.pack J (ren g p) _ _ _ _ (Succ j)y);[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 2 hh)|exact cost|exact last|].
 eapply ArithmeticHeadPathProgram.step;[eapply and_left;eapply and_right;exact m0|exact path|exact st| | |].
 - eapply transitive;[exact (move _ cert)|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact upper]].
 - apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 1 path).
 - eapply ArithmeticStandardBounds.head_bound;[exact room|exact (fit 1 ltac:(auto with arith))|exact (fit 4 ltac:(auto with arith))|eapply transitive;[exact cost|exact (fit 0 ltac:(auto with arith))]|].
   eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 2 last)|apply ArithmeticDigitBounds.extend_left].
Qed.
End ArithmeticGuardedHeadStripRows.
Print Assumptions ArithmeticGuardedHeadStripRows.prepend.
