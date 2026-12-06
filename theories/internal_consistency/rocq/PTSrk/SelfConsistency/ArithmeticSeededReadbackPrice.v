(** The cost of the counted prefix followed by the actual greedy suffix
    depends on ten scalar bounds. Its height is independent of both clocks. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticOrderDeductions ArithmeticTermTowerBounds
 ArithmeticSeededGreedyReadback ArithmeticGreedyReadbackPrice ArithmeticGreedyResidualReadback ArithmeticGreedySweepHistorySyntax ArithmeticGreedyWalkWitness
 ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticSeededReadbackPrice.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation budget:=ArithmeticSeededGreedyReadback.budget.
Local Abbreviation slots:=ArithmeticGreedyReadbackPrice.slots.
Lemma budget_sub q I J N n s j r f:subst_term f (budget q I J N n s j r)=budget (sub f q) (subst_term f I)(subst_term f J)(subst_term f N)
 (subst_term f n)(subst_term f s)(subst_term f j)(subst_term f r).
Proof. unfold budget;rewrite ArithmeticGreedyReadbackPrice.cap_sub;unfold ArithmeticGreedySweepHistorySyntax.carrier;cbn [subst_term];rewrite ArithmeticGreedyWalkWitness.width_subst;reflexivity. Qed.
Definition template:=budget (slots (Var 0)(Var 1)(Var 2)) (Var 3)(Var 4)(Var 5)(Var 6)(Var 7)(Var 8)(Var 9).
Lemma size:height template=308. Proof. vm_compute;reflexivity. Qed.
Theorem limit G q I J N n s j r A (B:forall i,derives G (Le (nth i [q 0;q 2;q 4;I;J;N;n;s;j;r] Zero) A)):
 derives G (Le (budget q I J N n s j r) (iterate 308 A)).
Proof.
 pose proof (expression_bound template G _ A B) as h;rewrite size in h;unfold template in h;rewrite budget_sub in h;exact h.
Qed.
End ArithmeticSeededReadbackPrice.
Print Assumptions ArithmeticSeededReadbackPrice.limit.
