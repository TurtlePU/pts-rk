(** Finite list operations used by variable substitution. Domain membership
    and the argument witnesses of an application are read in the same table. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticTreeDeductions ArithmeticPairDeductions
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments
 ArithmeticHornProofs ArithmeticClauseFormula ArithmeticFactTransport ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticQuantifierBlocks ArithmeticDomainDeductions ArithmeticScopeConstructors ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax.
From PTSrk.FiniteObservations Require Import ObservationProgram.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticHornProofs.ArithmeticHornProofs
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions
 ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Definition members := [member_first;member_next].
Definition args := [args_nil;args_cons].
Local Ltac select_group :=
  cbn [ObservationProgram.program heads List.app members args];
  repeat first [apply done|apply keep|eapply discard; [reflexivity|discriminate|]].
Lemma member_group : plan Maximum ObservationProgram.program members.
Proof. select_group. Qed.
Lemma args_group : plan Children ObservationProgram.program args.
Proof. select_group. Qed.

Lemma lookup_group : plan Lookup ObservationProgram.program [lookup_first;lookup_next].
Proof. select_group. Qed.

Definition cases_for op rules (selection : plan op ObservationProgram.program rules) G V R m H fields B
 (M : derives G (ObservationProgram.model V R m H)) (F : derives G (fact H (Succ V) op fields))
 (D : branches rules G V R m H (Succ V) (invoke op fields) B) : derives G B.
Proof.
  eapply run; [exact D|eapply (prune _ _ _ selection)].
  eapply member_instance; [exact M|eapply and_left; exact F|eapply and_right; exact F].
Defined.

Ltac head_fields r :=
  let h := eval cbv beta iota delta [member_first member_next args_nil args_cons lookup_first lookup_next sort_rule var_rule lam_rule app_rule make head body] in (head (body r)) in
  lazymatch h with invoke _ ?xs => constr:(xs) end.
Ltac read_field k :=
  lazymatch goal with
  | |- derives (matrix ?r ?R ?m ?H ?n (invoke ?op ?xs) :: ?C) _ =>
    let ys := head_fields r in
    let F := fresh "entry" in
    pose proof (argument _ r R m H n op ys xs k eq_refl (here C (matrix r R m H n (invoke op xs)))) as F;
    cbn [nth] in F; unfold up in F;
    rewrite ?ArithmeticCallSyntax.pair_rename, ?ArithmeticArgumentPruning.unary_rename, ?ArithmeticBinaryConstructors.binary_rename in F; exact F
  end.

Definition empty_absurd G V R m H q (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Maximum [atom GEmpty;q])) : derives G Bot.
Proof.
  eapply (cases_for _ _ member_group); [exact M|exact L|].
  cbn [members branches]; repeat split; unfold branch. all:
    eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty)); [cbn; lia|read_field 0].
Defined.

Definition membership G V R m H x xs q (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Maximum [pair_term x xs;q])) :
 derives G (Or (Eq x q) (fact H (Succ V) Maximum [xs;q])).
Proof.
  eapply (cases_for _ _ member_group); [exact M|exact L|].
  cbn [members branches]; repeat split; unfold branch,raise;
    cbn [rename_formula]; rewrite fact_rename; cbn [map].
  - apply or_left. eapply ArithmeticEquality.transitivity.
    + apply symmetry; eapply ArithmeticPairDeductions.first; read_field 0.
    + read_field 1.
  - apply or_right. eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 2]).
    + split; [eapply ArithmeticPairDeductions.second; read_field 0|].
      split; [read_field 1|exact tt].
    + eapply (recursive_premise _ member_next R m H (Succ V) (invoke Maximum [pair_term x xs;q]) 0 Maximum [Var 1;Var 2]);
        [cbn; lia|reflexivity|apply here].
Defined.
Print Assumptions membership.

Definition newest G V R m H xs E q (M : derives G (ObservationProgram.model V R m H))
 (L : derives G (fact H (Succ V) Lookup [binary GExtend E xs;Zero;q])) :
 derives G (fact H (Succ V) Maximum [xs;q]).
Proof.
  eapply (cases_for _ _ lookup_group); [exact M|exact L|].
  cbn [branches]; split; [|split; [|exact tt]]; unfold branch,raise; rewrite fact_rename; cbn [map].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 2]).
    + split; [eapply ArithmeticBinaryConstructors.binary_second; read_field 0|].
      split; [read_field 2|exact tt].
    + eapply (recursive_premise _ lookup_first R m H (Succ V) (invoke Lookup [binary GExtend E xs;Zero;q])
        0 Maximum [Var 0;Var 2]); [cbn; lia|reflexivity|apply here].
  - apply false_elim; eapply imp_elim; [apply arithmetic,successor_nonzero|read_field 1].
Defined.
Print Assumptions newest.
