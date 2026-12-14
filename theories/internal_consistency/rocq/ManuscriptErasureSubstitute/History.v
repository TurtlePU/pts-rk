(** Bounded course-of-values predicate for substitution under erasure. Only
    the carried operand changes donor under a binder. The body's Code, the
    full substitution, and both output tables stay in their own fixed models. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticLogicalDeductions ArithmeticPrefixRules.
From ManuscriptArithmeticTyping Require Import ErasureFunctionViews.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptErasureSubstitute Require Import RawWrites Donor Answer.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Definition task D (e:nat->term) d (v:nat->term):=
 Imp(erases(e 1)(e 2)(Succ(v 0))d(v 1))
 (Imp(sub(e 3)(e 4)(v 2)(v 3)d(v 5))(Imp(Le(v 2)(v 0))
 (Imp(Donor.live D e(v 0)(v 2)(v 3)(v 4))
 (result(e 10)(e 11)(e 12)(e 13)(v 0)(v 2)(v 4)(v 1)(v 5))))).
Definition schema D (_:bool):=task D(fun j=>Var(7+j))(Var 6)Var.
Definition past D e d:=BoundedWalk.past(BoundedWalk.both 6(schema D))e d.
Lemma matrix D b e d v:BoundedWalk.instance 6(schema D)b e d v=task D e d v.
Proof. unfold BoundedWalk.instance,schema,task,erases,sub,original;cbn[subst_formula];rewrite !fact_subst,Donor.live_sub,result_sub;reflexivity. Qed.
Lemma small D b (bound:bounded D):bounded(schema D b).
Proof. apply bounded_imp;[apply fact_bounded|]. apply bounded_imp;[apply fact_bounded|].
 apply bounded_imp;[constructor|]. apply bounded_imp;[apply Donor.live_small,bound|apply Answer.small]. Qed.
Definition child D G e d t v (p:derives G(past D e d))(enter:derives G(Le(Succ t)d))
 (room:forall j,j<6->derives G(Le(v j)(e 0))) : derives G(task D e t v).
Proof. pose proof(BoundedWalk.child _ _ _ true _ _ _ _ p enter room)as c;rewrite matrix in c;exact c. Qed.
Definition read D G e t v (d:derives G(task D e t v))
 (src:derives G(erases(e 1)(e 2)(Succ(v 0))t(v 1))) (full:derives G(sub(e 3)(e 4)(v 2)(v 3)t(v 5)))
 (cut:derives G(Le(v 2)(v 0))) (carry:derives G(Donor.live D e(v 0)(v 2)(v 3)(v 4))):
 derives G(result(e 10)(e 11)(e 12)(e 13)(v 0)(v 2)(v 4)(v 1)(v 5)).
Proof. exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ d src)full)cut)carry). Qed.
Print Assumptions child.
