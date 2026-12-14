(** Internal opcode inversion. A pruning plan only deletes clauses with a
    provably different literal head opcode; all selected witnesses, guards and
    bounded premise facts remain unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticFormulaActions
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticClauseInvariant ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator
  ArithmeticGroundHornSyntax ArithmeticFiniteRelationConsequences ArithmeticFiniteComprehension.
Module ArithmeticHornPruning.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticFiniteRelationConsequences.ArithmeticFiniteRelationConsequences
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.
Inductive plan (op:opcode) : list clause -> list clause -> Type :=
| done : plan op [] []
| keep c P Q : plan op P Q -> plan op (c::P) (c::Q)
| discard c P Q oq xs : head c=invoke oq xs -> opcode_number oq<>opcode_number op ->
    plan op P Q -> plan op (c::P) Q.
Definition impossible G c V T n op oq xs ys
  (E:head c=invoke oq ys) (H:opcode_number oq<>opcode_number op)
  (HC:derives G (clause_at c V T n (invoke op xs))) : derives G Bot.
Proof.
  rewrite clause_exact in HC;eapply eliminate;[|exact HC].
  change (derives (matrix c T n (invoke op xs)::context (local_count c) V G) Bot).
  assert (HE:derives (matrix c T n (invoke op xs)::context (local_count c) V G)
    (Eq (head c) (up (local_count c) (invoke op xs)))) by (eapply and_left;apply here).
  rewrite E in HE;unfold up in HE;rewrite invoke_rename in HE.
  eapply different_calls;[exact H|exact HE].
Defined.
Definition prune op P Q (HP:plan op P Q) : forall G V T n xs,
  derives G (program_at P V T n (invoke op xs))->derives G (program_at Q V T n (invoke op xs)).
Proof.
  induction HP as [|c P Q HP IH|c P Q oq xs E H HP IH];intros G V T n args HC;[exact HC| |].
  - rewrite program_cons in HC|-*;eapply or_elim;[exact HC|apply or_left,here|].
    apply or_right,IH,here.
  - rewrite program_cons in HC;eapply or_elim;[exact HC| |apply IH,here].
    apply false_elim;eapply impossible;[exact E|exact H|apply here].
Defined.
Definition member_instance G P V T n t
  (HL:derives G (least (operator P (shift_term V)) T n))
  (HB:derives G (Le (Succ t) n)) (HM:derives G (member T t)) :
  derives G (program_at P V T n t).
Proof.
  unfold program_at,inst;rewrite formula_subst,!instantiate_shift_term.
  eapply invert;[apply operator_bounded|exact HL|exact HB|exact HM].
Defined.
Definition member_selected G op P Q (HP:plan op P Q) V T n xs
  (HL:derives G (least (operator P (shift_term V)) T n))
  (HB:derives G (Le (Succ (invoke op xs)) n)) (HM:derives G (member T (invoke op xs))) :
  derives G (program_at Q V T n (invoke op xs)).
Proof. eapply prune;[exact HP|eapply member_instance;[exact HL|exact HB|exact HM]]. Defined.
End ArithmeticHornPruning.
Print Assumptions ArithmeticHornPruning.prune.
Print Assumptions ArithmeticHornPruning.member_selected.
