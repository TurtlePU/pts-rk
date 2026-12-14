(** Literal identity environments expose their actual parent and shift. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticIdentityEnvironmentViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
  ArithmeticHereditaryFacts.ArithmeticHereditaryFacts.
Definition point T h n E F H:=And (Eq H (binary GExtend F (unary TVar (nc 0))))
  (And (ArithmeticCheckerFacts.fact T h (slot Identity) [n;E]) (ArithmeticCheckerFacts.fact T h (slot EnvShift) [E;F])).
Definition result W T n H:=exists_block 2 W
  (point (up 2 T) (Succ (up 2 W)) (up 2 n) (Var 1) (Var 0) (up 2 H)).
Lemma point_bounded T h n E F H : bounded (point T h n E F H).
Proof. apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma result_bounded W T n H : bounded (result W T n H).
Proof. apply ArithmeticBoundedQuantifierBlocks.exists_bounded,point_bounded. Qed.
Lemma point_rename T h n E F H f : rename_formula f (point T h n E F H)=
  point (rename_term f T) (rename_term f h) (rename_term f n) (rename_term f E) (rename_term f F) (rename_term f H).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,unary_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma point_subst T h n E F H s : subst_formula s (point T h n E F H)=
  point (subst_term s T) (subst_term s h) (subst_term s n) (subst_term s E) (subst_term s F) (subst_term s H).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma result_rename W T n H f : rename_formula f (result W T n H)=
  result (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f H).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce G W T n E F H (BE:derives G (Le E W)) (BF:derives G (Le F W))
  (HE:derives G (Eq H (binary GExtend F (unary TVar (nc 0)))))
  (HP:derives G (fact T (Succ W) Identity [n;E]))
  (HS:derives G (fact T (Succ W) EnvShift [E;F])) : derives G (result W T n H).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>F|_=>E end)).
  - intros [|[|z]] Hz;try lia;assumption.
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition empty_case G W R d T H :
  branch identity_empty G W R d T (Succ W) (query Identity [Zero;H]) (Eq H (atom GEmpty)).
Proof.
  unfold branch;rewrite raise_zero.
  match goal with |-derives ?C _=>pose proof (argument C identity_empty R d T (Succ W) (slot Identity)
    [Zero;atom GEmpty] [Zero;H] 1 eq_refl (here _ _)) as HO end.
  cbn [nth local_count] in HO;unfold up in HO;rewrite term_identity in HO;apply symmetry;exact HO.
Defined.
Definition extension_rejects_zero G W R d T H A :
  branch identity_extension G W R d T (Succ W) (query Identity [Zero;H]) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C identity_extension R d T (Succ W) (slot Identity)
    [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [Zero;H] 0 eq_refl (here _ _)) as HI end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|exact HI].
Defined.
Definition empty_value G W R d T H (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) Identity [Zero;H])) : derives G (Eq H (atom GEmpty)).
Proof. eapply cases;[|exact HM|exact HF].
  split;[apply empty_case|split;[eapply extension_rejects_zero|exact tt]]. Defined.
Definition empty_rejects_successor G W R d T n H A :
  branch identity_empty G W R d T (Succ W) (query Identity [Succ n;H]) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C identity_empty R d T (Succ W) (slot Identity)
    [Zero;atom GEmpty] [Succ n;H] 0 eq_refl (here _ _)) as HI end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact HI].
Defined.
Definition extension_case G W R d T n H :
  branch identity_extension G W R d T (Succ W) (query Identity [Succ n;H]) (result W T n H).
Proof.
  unfold branch,raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C identity_extension R d T (Succ W) (slot Identity)
      [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [Succ n;H] 0 eq_refl (here _ _)) as HI;
    pose proof (argument C identity_extension R d T (Succ W) (slot Identity)
      [Succ (Var 0);binary GExtend (Var 2) (unary TVar (nc 0))] [Succ n;H] 1 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C identity_extension R d T (Succ W) (query Identity [Succ n;H])
      0 (slot Identity) [Var 0;Var 1] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
    pose proof (recursive_premise C identity_extension R d T (Succ W) (query Identity [Succ n;H])
      1 (slot EnvShift) [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
  eapply introduce;[apply under;exact (variable_bound 3 W G 1 ltac:(lia))|
    apply under;exact (variable_bound 3 W G 2 ltac:(lia))|apply symmetry;exact HO| |exact HS].
  eapply transport;[|exact HP].
  split;[eapply imp_elim;[apply arithmetic,successor_injective|exact HI]|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition successor_view G W R d T n H (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) Identity [Succ n;H])) : derives G (result W T n H).
Proof. eapply cases;[|exact HM|exact HF].
  split;[eapply empty_rejects_successor|split;[apply extension_case|exact tt]]. Defined.
End ArithmeticIdentityEnvironmentViews.
Print Assumptions ArithmeticIdentityEnvironmentViews.empty_value.
Print Assumptions ArithmeticIdentityEnvironmentViews.successor_view.
