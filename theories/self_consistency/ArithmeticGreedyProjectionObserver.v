(** One elementary enlargement of the pass carrier makes every child
    observation a genuine pass, including the virtual normal shortcut. The
    original substitution and normalized tables are reused verbatim. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticFactTransport ArithmeticPositiveMonotonicity ArithmeticParallelPassCarrier ArithmeticWorkerBodyParallelProgram ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticAtomicNormalPromotion ArithmeticSourceModelWitnesses.
Module ArithmeticGreedyProjectionObserver.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Definition capacity p seed:=Add seed (Add (radius p) (query (radius p) (radius p) (radius p))).
Lemma capacity_rename p seed f:rename_term f (capacity p seed)=capacity (ren f p) (rename_term f seed).
Proof. unfold capacity,query;cbn [rename_term];rewrite invoke_rename;reflexivity. Qed.
Definition graph p seed Z i:=match i with 0=>capacity p seed|5=>Z|_=>p i end.
Definition model_at p seed Z:=ArithmeticWorkerBodyParallelProgram.model (capacity p seed) (p 1) (Succ (p 2)) (p 3) (Succ (p 4)) Z.
Lemma model_rename p seed Z f:rename_formula f (model_at p seed Z)=model_at (ren f p) (rename_term f seed) (rename_term f Z).
Proof. unfold model_at;rewrite ArithmeticWorkerBodyParallelProgram.model_rename,capacity_rename;reflexivity. Qed.
Definition covers G p seed:derives G (And (Le seed (capacity p seed)) (And (Le (radius p) (capacity p seed)) (Le (p 0) (capacity p seed)))).
Proof. assert (H:derives G (Le (radius p) (capacity p seed))) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]). apply and_intro;[apply ArithmeticAdditionCancellation.extend_right|apply and_intro;[exact H|eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact H]]]. Defined.
Definition refl_include G R m:derives G (ArithmeticPositiveMonotonicity.included R R m).
Proof. apply all_intro;do 3 apply imp_intro;apply here. Defined.
Definition new_frame G p seed Z (P:derives G (frame p)) (M:derives G (model_at p seed Z)):derives G (frame (graph p seed Z)).
Proof. apply and_intro;[eapply and_left;exact P|apply and_intro;[eapply and_left;eapply and_right;exact P|exact M]]. Defined.
Definition numeric G p seed n t (N:derives G (Le n (radius p))) (T:derives G (Le t (radius p))):derives G (Le (query n t t) (capacity p seed)).
Proof.
 eapply transitive with (t:=query (radius p) (radius p) (radius p));[|eapply transitive;apply ArithmeticDigitBounds.extend_left].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|];cbn [tuple_term];apply ArithmeticStructuralCallBounds.pair_monotone;[exact N|apply ArithmeticStructuralCallBounds.pair_monotone;[exact T|apply ArithmeticStructuralCallBounds.pair_monotone;[exact T|apply reflexive]]].
Defined.
Definition promote G p n t (P:derives G (frame p)) (H:derives G (fixed p n t)):derives G (ArithmeticNormalizedFacts.fact (p 3) (Succ (p 4)) ArithmeticNormalizedProgram.Normal [n;t]).
Proof. eapply or_elim;[exact H|apply here|eapply ArithmeticAtomicNormalPromotion.atomic_normal;[eapply and_left;eapply and_right;apply under;exact P|apply here]]. Defined.
Theorem realize G p seed Z n t u (P:derives G (frame p)) (M:derives G (model_at p seed Z)) (O:derives G (obs p n t u)):derives G (actual (graph p seed Z) n t u).
Proof.
 eapply or_elim;[exact O| |].
 - match goal with |-derives (?C::?G0) _=>pose proof (and_left _ _ _ (here G0 C)) as term_normal;pose proof (and_right _ _ _ (here G0 C)) as last end.
   eapply ArithmeticFactTransport.transport;[|eapply (ArithmeticWorkerBodyParallelProgram.fixed _ (capacity p seed) (p 1) (Succ (p 2)) (p 3) (Succ (p 4)) Z n t);[apply under;exact M|eapply promote;[apply under;exact P|exact term_normal]|eapply numeric;[exact (ArithmeticParallelPassViewSyntax.fixed_field _ p n t 0 term_normal)|exact (ArithmeticParallelPassViewSyntax.fixed_field _ p n t 1 term_normal)]]].
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact last|exact tt]]].
 - eapply (ArithmeticParallelPassCarrier.lift _ (p 0) (capacity p seed) (p 1) (Succ (p 2)) (p 1) (Succ (p 2)) (p 3) (Succ (p 4)) (p 3) (Succ (p 4)) (p 5) Z);[do 2 eapply and_right;apply under;exact (covers G p seed)|apply reflexive|apply refl_include|apply reflexive|apply refl_include|do 2 eapply and_right;apply under;exact P|apply under;exact M|apply here].
Qed.
Theorem fresh G p seed X (use:forall J f Z,ext G J f->derives J (model_at (ren f p) (rename_term f seed) Z)->derives J (rename_formula f X)):derives G X.
Proof. eapply ex_elim;[exact (ArithmeticWorkerBodyParallelProgram.exists_model G (capacity p seed) (p 1) (Succ (p 2)) (p 3) (Succ (p 4)))|]. eapply (use _ S (Var 0));[apply ArithmeticSourceModelWitnesses.under_binder|unfold model_at;rewrite <-capacity_rename;eapply and_right;apply here]. Qed.
End ArithmeticGreedyProjectionObserver.
Print Assumptions ArithmeticGreedyProjectionObserver.realize.
