(** The original extension has one declaration-typing child. A proof of
    its prefix context can also be recovered from that same child key. *)
From Stdlib Require Import List.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptFormationDepth Require SymbolicRules.
From ManuscriptFormationHeight Require Original Depth.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk CostProgram.
From ManuscriptStandaloneWeak Require Input.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerRules ArithmeticModelCarrier
 ArithmeticTypedSourceContextOrigin ArithmeticTypedSourceTreeViews ArithmeticHornInstanceSyntax ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs := (fact R (Succ W) op xs).
Local Abbreviation raw W R := (model W R (Succ W)).
Local Abbreviation U := (unary TSort).
Definition declaration (a : env) := tj (a 0) (a 1) (a 4) (U (a 5)).
Definition guards G W R a := CostProgram.facts G W R (SymbolicRules.guards SymbolicRules.extend a).
Record frame G U0 P V H (a : env) c : Type := {
  extension : guards G U0 P a;
  tree : derives G (row U0 P Tree [c;declaration a]);
  height : derives G (Depth.tree V H c c)
}.
Arguments extension {_ _ _ _ _ _ _} _.
Arguments tree {_ _ _ _ _ _ _} _.
Arguments height {_ _ _ _ _ _ _} _.

Lemma from_guards G W R a (h : derives G (RuleGraph.guard W R RuleGraph.extend a)) :
 guards G W R a.
Proof.
 unfold RuleGraph.guard in h.
 cbn [RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules ArithmeticCheckerRules.rule_extend
      make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas] in h.
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst in h.
 cbn [map subst_term] in h.
 exact (and_left _ _ _ h,(and_left _ _ _ (and_right _ _ _ h),
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ h)),
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))),
  (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))),tt))))).
Qed.

Theorem at_receiver G W R U0 P V H a c
 (src : derives G (raw W R)) (dst : derives G (raw U0 P)) (dim : derives G (Depth.model V H))
 (grow : derives G (Le W U0)) (room : derives G (Le (Workspace.price W) V))
 (guard : derives G (RuleGraph.guard W R RuleGraph.extend a))
 (child : derives G (row W R Tree [c;declaration a])) : frame G U0 P V H a c.
Proof.
 pose (copy := fun op xs => ArithmeticModelCarrier.original_fact G W U0 R P op xs grow src dst).
 destruct (from_guards G W R a guard) as [num [ctx [scope [rank [next _]]]]].
 constructor.
 - exact (copy _ _ num,(copy _ _ ctx,(copy _ _ scope,(copy _ _ rank,(copy _ _ next,tt))))).
 - exact (copy _ _ child).
 - exact (Original.from_tree _ _ _ _ _ _ _ src dim room child).
Qed.

Definition layout (a : env) c t T q h (j : nat) :=
 match j with 7|8 => c |9 => t |10 => T |11 => q |12 => h |_ => a j end.

Definition weakening G U0 P V H a c t T q h
 (site : frame G U0 P V H a c)
 (typed : derives G (row U0 P Tree [q;tj (a 0) (a 1) t T]))
 (measured : derives G (Depth.tree V H q h)) :
 Input.source G U0 P V H (layout a c t T q h) :=
 Input.Source G U0 P V H _ (extension site) (tree site) (height site) typed measured.

Definition newest G U0 P V H a c (site : frame G U0 P V H a c) :
 Input.source G U0 P V H (layout a c (a 4) (U (a 5)) c c) :=
 weakening G U0 P V H a c _ _ c c site (tree site) (height site).

Theorem prefix G W R a c (src : derives G (raw W R))
 (child : derives G (row W R Tree [c;declaration a])) :
 derives G (ArithmeticTypedSourceContextOrigin.found W R c (a 0) (a 1)).
Proof.
 exact (ArithmeticTypedSourceContextOrigin.present G W R c ArithmeticTypedSourceContextOrigin.type_case
          (a 0) (a 1) (pair_term (a 4) (U (a 5))) src child).
Qed.
Print Assumptions at_receiver.
Print Assumptions newest.
Print Assumptions prefix.
