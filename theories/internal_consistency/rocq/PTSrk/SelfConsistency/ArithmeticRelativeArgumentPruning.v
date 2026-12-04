(** Internal constructor pruning for relative rules. The head argument is
    projected from the literal matrix before distinct constructor tags refute it. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticTreeDeductions
  ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticArgumentPruning
  ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornArguments.
Module ArithmeticRelativeArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticTreeDeductions.ArithmeticTreeDeductions
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Inductive plan (op:opcode) (field:nat) (tag:StructuralCodes.tag) : list rule->list rule->Type :=
| done:plan op field tag [] []
| keep r P Q:plan op field tag P Q->plan op field tag (r::P) (r::Q)
| discard r P Q args other a:head (body r)=invoke op args->nth field args Zero=unary other a->
  tag_number other<>tag_number tag->plan op field tag P Q->plan op field tag (r::P) Q.
Definition impossible G r V R m T n op field tag xs b args other a
  (EH:head (body r)=invoke op args) (EF:nth field args Zero=unary other a)
  (HQ:nth field xs Zero=unary tag b) (HD:tag_number other<>tag_number tag)
  (HC:derives G (rule_at r V R m T n (invoke op xs))) : derives G Bot.
Proof.
  rewrite rule_exact in HC;eapply eliminate;[|exact HC].
  change (derives (matrix r R m T n (invoke op xs)::context (local_count (body r)) V G) Bot).
  match goal with |-derives ?C _=>
    pose proof (argument C r R m T n op args xs field EH (here _ _)) as HE end.
  rewrite EF,HQ in HE;unfold up in HE;rewrite unary_rename in HE.
  eapply unary_distinct;[exact HD|exact HE].
Defined.
Definition prune op field tag P Q (HP:plan op field tag P Q) : forall G V R m T n xs b,
  nth field xs Zero=unary tag b->derives G (program_at P V R m T n (invoke op xs))->
  derives G (program_at Q V R m T n (invoke op xs)).
Proof.
  induction HP as [|r P Q HP IH|r P Q args other a EH EF HD HP IH];intros G V R m T n xs b HQ HC;[exact HC| |].
  - change (derives G (Or (rule_at r V R m T n (invoke op xs)) (program_at P V R m T n (invoke op xs)))) in HC.
    eapply or_elim;[exact HC|apply or_left,here|].
    apply or_right;eapply IH;[exact HQ|apply here].
  - change (derives G (Or (rule_at r V R m T n (invoke op xs)) (program_at P V R m T n (invoke op xs)))) in HC.
    eapply or_elim;[exact HC| |eapply IH;[exact HQ|apply here]].
    apply false_elim;eapply impossible;[exact EH|exact EF|exact HQ|exact HD|apply here].
Defined.
End ArithmeticRelativeArgumentPruning.
Print Assumptions ArithmeticRelativeArgumentPruning.prune.
