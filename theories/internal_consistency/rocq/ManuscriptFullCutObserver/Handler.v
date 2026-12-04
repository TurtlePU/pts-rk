(** True-cut node handlers on the emitted physical tree. The surviving
    variable interface takes the bump produced by the actual variable split. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump.
From ManuscriptFullCutWalk Require Site.
From ManuscriptShiftInduction Require Emit.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph.
From ManuscriptShiftNodes Require Edges.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFullCutObserver Require Schema Binder Seal Evidence Sort Tables.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation op_of:=TaggedReplay.instruction.
Theorem nonvariable op (other:op<>variable_case):
 ManuscriptFullCutWalk.Site.handler Seal.observer Tables.X true(op_of op).
Proof.
 intros G e v s a ps b t D step eq small fresh tests ports.
 eapply(Seal.issued G e v s op a ps b Zero Zero D fresh).
 pose(raw:=and_left _ _ _(and_left _ _ _(ManuscriptFullCutWalk.Site.setup D))).
 destruct op.
 - exact(ManuscriptFullCutObserver.Sort.issued _ _ _ _ _ _ _ _ D eq).
 - exact(False_rect _ (other eq_refl)).
 - pose(r:=ManuscriptFullCutObserver.Binder.ranks _ _ _ product_case _ _ _ (left eq_refl) raw (ManuscriptFullCutWalk.Site.children D)ports).
   exact(and_intro _ _ _ (fst r)(snd r)).
 - pose(r:=ManuscriptFullCutObserver.Binder.ranks _ _ _ lambda_case _ _ _ (right eq_refl) raw (ManuscriptFullCutWalk.Site.children D)ports).
   exact(and_intro _ _ _ (fst r)(snd r)).
 - apply eq_reflexivity.
 - apply eq_reflexivity.
Qed.
Theorem survivor G e v s a ps b n k
 (D:ManuscriptFullCutWalk.Site.site G Tables.X true e v s RuleGraph.variable a ps)
 (fresh:derives G(RuleGraph.guard(e 5)(e 6)RuleGraph.variable b))
 (base:derives G(Schema.num e[e 12;n]))(level:derives G(Schema.num e[a 0;Succ(Add n k)]))
 (bump:derives G(ArithmeticIndexBump.bump k(b 5)(a 5))):
 Emit.seal G ManuscriptFullCutObserver.Schema.K e RuleGraph.variable a b ps.
Proof.
 exact(Seal.issued _ _ _ _ variable_case _ _ _ n k D fresh
 (and_intro _ _ _ base(and_intro _ _ _ level bump))).
Qed.
Theorem weak_tables G e (all:derives G(subst_formula e Tables.X)):
 derives G(subst_formula e ManuscriptShiftSchema.Models.X).
Proof. rewrite Tables.applied in all;rewrite ManuscriptShiftSchema.Models.applied;exact(Tables.weak _ _ all). Qed.
Print Assumptions nonvariable.
Print Assumptions survivor.
