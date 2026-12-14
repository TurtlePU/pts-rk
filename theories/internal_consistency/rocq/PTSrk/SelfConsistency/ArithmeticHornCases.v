(** Elimination of original Horn instances with a typed list of actual EA
    branch deductions. Branches see exactly the bounded local witnesses. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticCheckerProgram
  ArithmeticCheckerRules ArithmeticCheckerInversion ArithmeticPositiveClosureSyntax ArithmeticBoundedHornOperator
  ArithmeticFiniteComprehension.
Module ArithmeticHornCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerRules.ArithmeticCheckerRules
  ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticBoundedHornOperator.ArithmeticBoundedHornOperator ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.
Definition branch c G V T n t B := derives (matrix c T n t::context (local_count c) V G)
  (raise (local_count c) B).
Fixpoint branches P G V T n t B : Type := match P with
| []=>unit | c::P=>(branch c G V T n t B * branches P G V T n t B)%type end.
Definition branch_weaken c G H V T n t B (HI:incl G H) (D:branch c G V T n t B) : branch c H V T n t B.
Proof. eapply weaken;[|exact D];intros X [<-|HX];[left;reflexivity|right].
  eapply context_inclusion;[exact HI|exact HX]. Defined.
Definition branches_weaken P : forall G H V T n t B,incl G H->
  branches P G V T n t B->branches P H V T n t B.
Proof. induction P;intros G H V T n t B HI D;[exact tt|].
  split;[eapply branch_weaken;[exact HI|exact (fst D)]|eapply IHP;[exact HI|exact (snd D)]]. Defined.
Definition run_branch c G V T n t B (D:branch c G V T n t B)
  (HC:derives G (clause_at c V T n t)) : derives G B.
Proof. rewrite clause_exact in HC;eapply eliminate;[exact D|exact HC]. Defined.
Definition run P : forall G V T n t B,branches P G V T n t B->
  derives G (program_at P V T n t)->derives G B.
Proof.
  induction P;intros G V T n t B D HC;[apply false_elim;exact HC|].
  rewrite program_cons in HC;eapply or_elim;[exact HC| |].
  - eapply run_branch;[eapply branch_weaken;[|exact (fst D)];intros X HX;right;exact HX|apply here].
  - eapply IHP;[eapply branches_weaken;[|exact (snd D)];intros X HX;right;exact HX|apply here].
Defined.
Definition checker G op V T n xs B (D:branches (selected op) G V T n (invoke op xs) B)
  (HL:derives G (least (operator ArithmeticCheckerRules.program (shift_term V)) T n))
  (HB:derives G (Le (Succ (invoke op xs)) n)) (HM:derives G (member T (invoke op xs))) : derives G B.
Proof. eapply run;[exact D|eapply ArithmeticCheckerInversion.invert;[exact HL|exact HB|exact HM]]. Defined.
End ArithmeticHornCases.
Print Assumptions ArithmeticHornCases.run.
Print Assumptions ArithmeticHornCases.checker.
