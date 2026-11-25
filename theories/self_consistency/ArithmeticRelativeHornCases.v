(** Actual bounded inversion and branch elimination for the relative Horn
    relation. External facts remain guarded facts of the supplied source table. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticHornProofs ArithmeticClauseFormula ArithmeticClauseInvariant ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallBounds
  ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax ArithmeticFiniteComprehension ArithmeticFiniteRelationConsequences
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.
Module ArithmeticRelativeHornCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseInvariant.ArithmeticClauseInvariant ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds
  ArithmeticPositiveSyntax.ArithmeticPositiveSyntax ArithmeticPositiveClosureSyntax.ArithmeticPositiveClosureSyntax
  ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteRelationConsequences.ArithmeticFiniteRelationConsequences
  ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions.
Definition branch r G V R m T n t B:=derives
  (matrix r R m T n t::context (local_count (body r)) V G) (raise (local_count (body r)) B).
Fixpoint branches P G V R m T n t B : Type:=match P with
|[]=>unit|r::P=>(branch r G V R m T n t B * branches P G V R m T n t B)%type end.
Definition branch_weaken r G H V R m T n t B (HI:incl G H) (D:branch r G V R m T n t B) : branch r H V R m T n t B.
Proof. eapply weaken;[|exact D];intros X [<-|HX];[left;reflexivity|right].
  eapply context_inclusion;[exact HI|exact HX]. Defined.
Definition branches_weaken P : forall G H V R m T n t B,incl G H->
  branches P G V R m T n t B->branches P H V R m T n t B.
Proof. induction P;intros G H V R m T n t B HI D;[exact tt|].
  split;[eapply branch_weaken;[exact HI|exact (fst D)]|eapply IHP;[exact HI|exact (snd D)]]. Defined.
Definition run_branch r G V R m T n t B (D:branch r G V R m T n t B)
  (HC:derives G (rule_at r V R m T n t)) : derives G B.
Proof. rewrite rule_exact in HC;eapply eliminate;[exact D|exact HC]. Defined.
Definition run P : forall G V R m T n t B,branches P G V R m T n t B->
  derives G (program_at P V R m T n t)->derives G B.
Proof.
  induction P;intros G V R m T n t B D HC;[apply false_elim;exact HC|].
  change (derives G (Or (rule_at a V R m T n t) (program_at P V R m T n t))) in HC.
  eapply or_elim;[exact HC| |].
  - eapply run_branch;[eapply branch_weaken;[|exact (fst D)];intros X HX;right;exact HX|apply here].
  - eapply IHP;[eapply branches_weaken;[|exact (snd D)];intros X HX;right;exact HX|apply here].
Defined.
Inductive plan (op:opcode) : list rule->list rule->Type :=
| done:plan op [] []
| keep r P Q:plan op P Q->plan op (r::P) (r::Q)
| discard r P Q oq xs:head (body r)=invoke oq xs->opcode_number oq<>opcode_number op->
  plan op P Q->plan op (r::P) Q.
Definition impossible G r V R m T n op oq xs ys
  (E:head (body r)=invoke oq ys) (H:opcode_number oq<>opcode_number op)
  (HC:derives G (rule_at r V R m T n (invoke op xs))) : derives G Bot.
Proof.
  rewrite rule_exact in HC;eapply eliminate;[|exact HC].
  change (derives (matrix r R m T n (invoke op xs)::context (local_count (body r)) V G) Bot).
  assert (HE:derives (matrix r R m T n (invoke op xs)::context (local_count (body r)) V G)
    (Eq (head (body r)) (up (local_count (body r)) (invoke op xs)))) by (eapply and_left;apply here).
  rewrite E in HE;unfold up in HE;rewrite invoke_rename in HE.
  eapply different_calls;[exact H|exact HE].
Defined.
Definition prune op P Q (HP:plan op P Q) : forall G V R m T n xs,
  derives G (program_at P V R m T n (invoke op xs))->derives G (program_at Q V R m T n (invoke op xs)).
Proof.
  induction HP as [|r P Q HP IH|r P Q oq xs E H HP IH];intros G V R m T n args HC;[exact HC| |].
  - change (derives G (Or (rule_at r V R m T n (invoke op args)) (program_at P V R m T n (invoke op args)))) in HC.
    eapply or_elim;[exact HC|apply or_left,here|apply or_right,IH,here].
  - change (derives G (Or (rule_at r V R m T n (invoke op args)) (program_at P V R m T n (invoke op args)))) in HC.
    eapply or_elim;[exact HC| |apply IH,here].
    apply false_elim;eapply impossible;[exact E|exact H|apply here].
Defined.
Definition member_instance G P V R m T n t
  (HL:derives G (least (operator P (shift_term V) (shift_term R) (shift_term m)) T n))
  (HB:derives G (Le (Succ t) n)) (HM:derives G (member T t)) : derives G (program_at P V R m T n t).
Proof.
  unfold program_at,inst;rewrite formula_subst,!instantiate_shift_term.
  eapply invert;[apply operator_bounded|exact HL|exact HB|exact HM].
Defined.
End ArithmeticRelativeHornCases.
Print Assumptions ArithmeticRelativeHornCases.run.
Print Assumptions ArithmeticRelativeHornCases.prune.
Print Assumptions ArithmeticRelativeHornCases.member_instance.
