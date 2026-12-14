(** Exact internal pruning by an input constructor. This composes with opcode
    pruning and keeps the selected original clauses completely unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
  ArithmeticEquality ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticCallSyntax
  ArithmeticTreeDeductions ArithmeticCallArguments ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax
  ArithmeticCheckerFacts ArithmeticCheckerInversion.
Module ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticTreeDeductions.ArithmeticTreeDeductions ArithmeticCallArguments.ArithmeticCallArguments
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticCheckerInversion.ArithmeticCheckerInversion.
Lemma nth_rename xs : forall i f,nth i (map (rename_term f) xs) Zero=rename_term f (nth i xs Zero).
Proof. induction xs;intros [|i] f;cbn [nth map rename_term];auto. Qed.
Lemma unary_rename tag x f : rename_term f (unary tag x)=unary tag (rename_term f x).
Proof. unfold unary,atom;rewrite pair_rename,numeral_rename;reflexivity. Qed.
Inductive plan (op:opcode) (field:nat) (tag:StructuralCodes.tag) : list clause -> list clause -> Type :=
| done : plan op field tag [] []
| keep c P Q : plan op field tag P Q -> plan op field tag (c::P) (c::Q)
| discard c P Q args other a : head c=invoke op args -> nth field args Zero=unary other a ->
    tag_number other<>tag_number tag -> plan op field tag P Q -> plan op field tag (c::P) Q.
Definition impossible G c V T n op field tag xs b args other a
  (EH:head c=invoke op args) (EF:nth field args Zero=unary other a)
  (HQ:nth field xs Zero=unary tag b) (HD:tag_number other<>tag_number tag)
  (HC:derives G (clause_at c V T n (invoke op xs))) : derives G Bot.
Proof.
  rewrite clause_exact in HC;eapply eliminate;[|exact HC].
  change (derives (matrix c T n (invoke op xs)::context (local_count c) V G) Bot).
  match goal with |-derives ?C _=>assert (HE:derives C (Eq (head c) (up (local_count c) (invoke op xs))))
    by (eapply and_left;apply here) end.
  rewrite EH in HE;unfold up in HE;rewrite invoke_rename in HE.
  pose proof (argument _ op op args _ field HE) as D.
  rewrite EF,nth_rename,HQ,unary_rename in D.
  eapply unary_distinct;[exact HD|exact D].
Defined.
Definition prune op field tag P Q (HP:plan op field tag P Q) : forall G V T n xs b,
  nth field xs Zero=unary tag b->derives G (program_at P V T n (invoke op xs))->
  derives G (program_at Q V T n (invoke op xs)).
Proof.
  induction HP as [|c P Q HP IH|c P Q args other a EH EF HD HP IH];intros G V T n xs b HQ HC;[exact HC| |].
  - rewrite program_cons in HC|-*;eapply or_elim;[exact HC|apply or_left,here|].
    apply or_right;eapply IH;[exact HQ|apply here].
  - rewrite program_cons in HC;eapply or_elim;[exact HC| |eapply IH;[exact HQ|apply here]].
    apply false_elim;eapply impossible;[exact EH|exact EF|exact HQ|exact HD|apply here].
Defined.
Definition checker G op field tag Q (HP:plan op field tag (selected op) Q) V T n xs b
  (HQ:nth field xs Zero=unary tag b) (HL:derives G (model V T n)) (HF:derives G (fact T n op xs)) :
  derives G (program_at Q V T n (invoke op xs)).
Proof. eapply prune;[exact HP|exact HQ|eapply ArithmeticCheckerInversion.invert;
  [exact HL|eapply and_left;exact HF|eapply and_right;exact HF]]. Defined.
End ArithmeticArgumentPruning.
Print Assumptions ArithmeticArgumentPruning.prune.
Print Assumptions ArithmeticArgumentPruning.checker.
