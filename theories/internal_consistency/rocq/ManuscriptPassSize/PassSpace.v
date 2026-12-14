(** A single numerical ceiling for the raw terms in one marked degree pass.
    The carried sort threshold also covers the depth and the new node count.
    None of the bounds depends on the code of a processed subtree. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionCancellation ArithmeticAdditionOrder
 ArithmeticExponentLaws ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTermNodesProgram
 ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodySortCode
 ArithmeticBoundedTermNodes ArithmeticRawExponentBudget ArithmeticTermTowerBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.

Definition payload z := Add z (Exp z).
Definition ceiling z := Exp (ArithmeticRawExponentBudget.exponent (payload z) Zero (Exp z)).
Definition levels := ArithmeticTermTowerBounds.height (ceiling (Var 0)).

Lemma ceiling_ren z f : rename_term f (ceiling z) = ceiling (rename_term f z).
Proof. unfold ceiling. cbn [rename_term]. rewrite ArithmeticRawExponentBudget.exponent_rename. reflexivity. Qed.

Lemma fixed_height G z : derives G (Le (ceiling z) (ArithmeticTermTowerBounds.iterate levels z)).
Proof.
 exact (ArithmeticTermTowerBounds.expression_bound (ceiling (Var 0)) G (fun _ => z) z
   (fun _ => reflexive G z)).
Qed.

Lemma bound G W R C H V T z n t s
 (models : derives G (ArithmeticWorkerBodySortCodeSyntax.model W R C H V T))
 (scope : derives G (fact R (Succ W) Scope [n;t]))
 (nodes : derives G (ArithmeticTermNodesProgram.fact C H t s))
 (sorts : derives G (ArithmeticWorkerBodySortSupport.fact V T (payload z) t))
 (depth : derives G (Le n z)) (mass : derives G (Le s (Exp z))) :
 derives G (Le t (ceiling z)).
Proof.
 pose proof (ArithmeticWorkerBodySortCode.bound _ _ _ _ _ _ _ _ _ _ _ models scope nodes sorts
   (ArithmeticAdditionOrder.monotone _ _ _ _ _ depth mass)) as padded.
 eapply transitive; [apply ArithmeticAdditionCancellation.extend_right|].
 eapply transitive; [exact padded|].
 apply ArithmeticExponentLaws.monotone, ArithmeticRawExponentBudget.monotone, mass.
Qed.

Lemma from_entry G W R C H V T z n t
 (models : derives G (ArithmeticWorkerBodySortCodeSyntax.model W R C H V T))
 (scope : derives G (fact R (Succ W) Scope [n;t]))
 (nodes : derives G (ArithmeticBoundedTermNodes.entry C H (Exp z) t))
 (sorts : derives G (ArithmeticWorkerBodySortSupport.fact V T (payload z) t))
 (depth : derives G (Le n z)) : derives G (Le t (ceiling z)).
Proof.
 pose proof (renaming _ _ S models) as M; rewrite ArithmeticWorkerBodySortCodeSyntax.model_rename in M.
 pose proof (renaming _ _ S scope) as P; rewrite fact_rename in P; cbn [map rename_term] in P.
 pose proof (renaming _ _ S sorts) as U; rewrite ArithmeticWorkerBodySortSupport.fact_rename in U.
 pose proof (renaming _ _ S depth) as N.
 eapply ex_elim; [exact nodes|]. unfold shift_formula; cbn [rename_formula]; rewrite ceiling_ren.
 eapply bound; [apply under;exact M|apply under;exact P|eapply and_right;apply here|
   apply under;exact U|apply under;exact N|eapply and_left;apply here].
Qed.
Print Assumptions fixed_height.
Print Assumptions from_entry.
