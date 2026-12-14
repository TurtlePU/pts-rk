(** Exact zero and successor Push views retain actual identity/shift witnesses. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticClauseAssignments
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticWitnessAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions
  ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryProgram ArithmeticHereditaryFacts.
Module ArithmeticPushEnvironmentViews.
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
Definition base T d n u E H:=And (Eq H (binary GExtend E u))
  (ArithmeticCheckerFacts.fact T d (slot Identity) [n;E]).
Definition node T d m n u E F H:=And (Eq H (binary GExtend F (unary TVar (nc 0))))
  (And (ArithmeticCheckerFacts.fact T d (slot Push) [m;n;u;E]) (ArithmeticCheckerFacts.fact T d (slot EnvShift) [E;F])).
Definition base_result W T n u H:=exists_block 1 W
  (base (up 1 T) (Succ (up 1 W)) (up 1 n) (up 1 u) (Var 0) (up 1 H)).
Definition node_result W T m n u H:=exists_block 2 W
  (node (up 2 T) (Succ (up 2 W)) (up 2 m) (up 2 n) (up 2 u) (Var 1) (Var 0) (up 2 H)).
Lemma base_bounded T d n u E H : bounded (base T d n u E H).
Proof. apply bounded_and;[constructor|apply fact_bounded]. Qed.
Lemma base_rename T d n u E H f : rename_formula f (base T d n u E H)=
  base (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f u) (rename_term f E) (rename_term f H).
Proof. unfold base;cbn [rename_formula];rewrite binary_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma base_subst T d n u E H s : subst_formula s (base T d n u E H)=
  base (subst_term s T) (subst_term s d) (subst_term s n) (subst_term s u) (subst_term s E) (subst_term s H).
Proof. unfold base;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma node_bounded T d m n u E F H : bounded (node T d m n u E F H).
Proof. apply bounded_and;[constructor|apply bounded_and;apply fact_bounded]. Qed.
Lemma node_rename T d m n u E F H f : rename_formula f (node T d m n u E F H)=
  node (rename_term f T) (rename_term f d) (rename_term f m) (rename_term f n) (rename_term f u) (rename_term f E) (rename_term f F) (rename_term f H).
Proof. unfold node;cbn [rename_formula];rewrite binary_rename,unary_rename,!ArithmeticCheckerFacts.fact_rename;reflexivity. Qed.
Lemma node_subst T d m n u E F H s : subst_formula s (node T d m n u E F H)=
  node (subst_term s T) (subst_term s d) (subst_term s m) (subst_term s n) (subst_term s u) (subst_term s E) (subst_term s F) (subst_term s H).
Proof. unfold node;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma base_result_bounded W T n u H : bounded (base_result W T n u H).
Proof. apply exists_bounded,base_bounded. Qed.
Lemma base_result_rename W T n u H f : rename_formula f (base_result W T n u H)=
  base_result (rename_term f W) (rename_term f T) (rename_term f n) (rename_term f u) (rename_term f H).
Proof. unfold base_result;rewrite block_rename,base_rename;cbn [rename_term];rewrite !up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Lemma node_result_bounded W T m n u H : bounded (node_result W T m n u H).
Proof. apply exists_bounded,node_bounded. Qed.
Lemma node_result_rename W T m n u H f : rename_formula f (node_result W T m n u H)=
  node_result (rename_term f W) (rename_term f T) (rename_term f m) (rename_term f n) (rename_term f u) (rename_term f H).
Proof. unfold node_result;rewrite block_rename,node_rename;cbn [rename_term];rewrite !up_rename;cbn [rename_term lift_many lift_rename];reflexivity. Qed.
Definition introduce_base G W T n u E H (BE:derives G (Le E W))
  (HE:derives G (Eq H (binary GExtend E u))) (HI:derives G (fact T (Succ W) Identity [n;E])) : derives G (base_result W T n u H).
Proof.
  unfold base_result;eapply (ArithmeticWitnessAssignments.witnesses _ 1 _ _ (fun _=>E)).
  - intros [|z] Hz;try lia;exact BE.
  - rewrite base_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;assumption.
Defined.
Definition introduce_node G W T m n u E F H (BE:derives G (Le E W)) (BF:derives G (Le F W))
  (HE:derives G (Eq H (binary GExtend F (unary TVar (nc 0)))))
  (HP:derives G (fact T (Succ W) Push [m;n;u;E])) (HS:derives G (fact T (Succ W) EnvShift [E;F])) :
  derives G (node_result W T m n u H).
Proof.
  unfold node_result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>F|_=>E end)).
  - intros [|[|z]] Hz;try lia;assumption.
  - rewrite node_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition base_case G W R d T n u H :
  branch push_zero G W R d T (Succ W) (query Push [Zero;n;u;H]) (base_result W T n u H).
Proof.
  unfold branch,raise;rewrite base_result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C push_zero R d T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [Zero;n;u;H] 1 eq_refl (here _ _)) as HN;
    pose proof (argument C push_zero R d T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [Zero;n;u;H] 2 eq_refl (here _ _)) as HU;
    pose proof (argument C push_zero R d T (Succ W) (slot Push)
      [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [Zero;n;u;H] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C push_zero R d T (Succ W) (query Push [Zero;n;u;H])
      0 (slot Identity) [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HI end.
  eapply introduce_base;[apply under;exact (variable_bound 3 W G 2 ltac:(lia))| |].
  - eapply transitivity;[apply symmetry;exact HO|apply binary_equal;[apply eq_reflexivity|exact HU]].
  - eapply transport;[|exact HI];split;[exact HN|split;[apply eq_reflexivity|exact tt]].
Defined.
Definition successor_rejects_zero G W R d T n u H A :
  branch push_successor G W R d T (Succ W) (query Push [Zero;n;u;H]) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C push_successor R d T (Succ W) (slot Push)
    [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [Zero;n;u;H] 0 eq_refl (here _ _)) as HI end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|exact HI].
Defined.
Definition base_view G W R d T n u H (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) Push [Zero;n;u;H])) : derives G (base_result W T n u H).
Proof. eapply cases;[|exact HM|exact HF].
  split;[apply base_case|split;[eapply successor_rejects_zero|exact tt]]. Defined.
Definition zero_rejects_successor G W R d T m n u H A :
  branch push_zero G W R d T (Succ W) (query Push [Succ m;n;u;H]) A.
Proof.
  unfold branch;apply false_elim.
  match goal with |-derives ?C _=>pose proof (argument C push_zero R d T (Succ W) (slot Push)
    [Zero;Var 0;Var 1;binary GExtend (Var 2) (Var 1)] [Succ m;n;u;H] 0 eq_refl (here _ _)) as HI end.
  eapply imp_elim;[apply arithmetic,successor_nonzero|apply symmetry;exact HI].
Defined.
Definition node_case G W R d T m n u H :
  branch push_successor G W R d T (Succ W) (query Push [Succ m;n;u;H]) (node_result W T m n u H).
Proof.
  unfold branch,raise;rewrite node_result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C push_successor R d T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [Succ m;n;u;H] 0 eq_refl (here _ _)) as HM;
    pose proof (argument C push_successor R d T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [Succ m;n;u;H] 1 eq_refl (here _ _)) as HN;
    pose proof (argument C push_successor R d T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [Succ m;n;u;H] 2 eq_refl (here _ _)) as HU;
    pose proof (argument C push_successor R d T (Succ W) (slot Push)
      [Succ (Var 0);Var 1;Var 2;binary GExtend (Var 4) (unary TVar (nc 0))] [Succ m;n;u;H] 3 eq_refl (here _ _)) as HO;
    pose proof (recursive_premise C push_successor R d T (Succ W) (query Push [Succ m;n;u;H])
      0 (slot Push) [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HP;
    pose proof (recursive_premise C push_successor R d T (Succ W) (query Push [Succ m;n;u;H])
      1 (slot EnvShift) [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here _ _)) as HS end.
  eapply introduce_node;[apply under;exact (variable_bound 5 W G 3 ltac:(lia))|
    apply under;exact (variable_bound 5 W G 4 ltac:(lia))|apply symmetry;exact HO| |exact HS].
  eapply transport;[|exact HP].
  split;[eapply imp_elim;[apply arithmetic,successor_injective|exact HM]|].
  split;[exact HN|split;[exact HU|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition successor_view G W R d T m n u H (HM:derives G (model W R d T (Succ W)))
  (HF:derives G (fact T (Succ W) Push [Succ m;n;u;H])) : derives G (node_result W T m n u H).
Proof. eapply cases;[|exact HM|exact HF].
  split;[eapply zero_rejects_successor|split;[apply node_case|exact tt]]. Defined.
End ArithmeticPushEnvironmentViews.
Print Assumptions ArithmeticPushEnvironmentViews.base_view.
Print Assumptions ArithmeticPushEnvironmentViews.successor_view.
