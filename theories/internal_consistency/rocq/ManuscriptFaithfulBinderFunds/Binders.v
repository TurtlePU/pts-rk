(** The first physical child of a product or abstraction is the domain
    formation. Its two uses in the shift height charge the same child slot. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticHornInstanceSyntax
 ArithmeticCallSyntax ArithmeticTypedSourceTreeViews.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptLookupPhysical Require Physical.
From ManuscriptWeakHorizon Require Horizon.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticTreeCodes.ArithmeticTreeCodes.

Definition rule (k : bool) := if k then RuleGraph.product else RuleGraph.abstraction.
Definition dom_grade (k : bool) (a : env) := if k then a 6 else a 7.
Definition dom_value (k : bool) (a : env) := if k then a 8 else a 9.
Definition frame k (a : env) : env := fun i =>
 match i with 5 => dom_grade k a | 6 => dom_value k a | _ => a i end.
Definition parent k a c tail := RuleGraph.digit (rule k) a (c :: tail).
Definition tag (k : bool) := nc (if k then 4 else 5).
Definition registers (k : bool) (a : env) := if k
 then codes [a 0;a 1;a 4;a 5;a 6;a 7]
 else codes [a 0;a 1;a 4;a 5;a 6;a 7;a 8].

Lemma physical_key k a : RuleGraph.key (rule k) a = pair_term (tag k) (registers k a).
Proof. destruct k; reflexivity. Qed.

Lemma declaration k a : nth_error (RuleGraph.kids (rule k) a) 0 =
 Some (Physical.declaration (frame k a)).
Proof. destruct k; reflexivity. Qed.

Local Ltac literal_guard :=
 cbn [rule frame dom_grade dom_value RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product ArithmeticCheckerRules.rule_lambda ArithmeticCheckerRules.rule_extend
 make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in *.
Local Ltac take h := first [exact h | exact (and_left _ _ _ h) |
 let rest := constr:(and_right _ _ _ h) in take rest].

Lemma guard G k W R a (real : derives G (RuleGraph.guard W R (rule k) a)) :
 derives G (RuleGraph.guard W R RuleGraph.extend (frame k a)).
Proof.
 destruct k; unfold RuleGraph.guard in *; literal_guard;
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in *;
 cbn [map subst_term frame dom_grade dom_value] in *.
 all: repeat first [solve [take real] | apply and_intro | apply eq_reflexivity].
Qed.

Lemma height G k a c tail : derives G (Le (Add (Succ c) c) (parent k a c tail)).
Proof.
 exact (Horizon.parent G (RuleGraph.label (rule k) a) (RuleGraph.key (rule k) a)
   (c :: tail) 0 0 c c (fun _ => c) (parent k a c tail)
   eq_refl eq_refl (reflexive G c) (reflexive G c) (eq_reflexivity _ _)).
Qed.

Theorem hcap G (t : env) k a c tail (entry : derives G (TraceEntry.entry t))
 (node : derives G (fact (t 21) (Succ (t 20)) Tree
   [parent k a c tail;RuleGraph.label (rule k) a]))
 (occ : derives G (PhysicalOccurrence.occurs (t 20) (t 8) (parent k a c tail))) :
 derives G (Le (Add (Succ c) c) (t 8)).
Proof.
 eapply transitive; [exact (height G k a c tail)|].
 pose (root := and_right _ _ _ (and_left _ _ _ entry)).
 unfold ManuscriptPassSize.RankWindow.input in root.
 eapply PhysicalOccurrence.below_root; [|exact (Payment.within _ _ _ _ _ 0 node)|exact occ].
 unfold ArithmeticTypedSourceTreeViews.root_point in *.
 exact (Payment.within _ _ _ _ _ 0 (and_left _ _ _ (and_left _ _ _ root))).
Qed.

Print Assumptions guard.
Print Assumptions hcap.
