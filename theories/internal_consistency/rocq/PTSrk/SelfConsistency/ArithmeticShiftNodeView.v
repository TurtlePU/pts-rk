(** Recover both annotated children of an original binary Shift output.
    The three constructors share one guarded bounded existential view. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticWitnessAssignments.
Module ArithmeticShiftNodeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Definition point q T n k a b u x y:=And (Eq u (binary (tag q) x y))
  (And (fact T n Shift [k;a;x]) (fact T n Shift [next q k;b;y])).
Definition result q W T k a b u:=exists_block 2 W
  (point q (up 2 T) (Succ (up 2 W)) (up 2 k) (up 2 a) (up 2 b) (up 2 u) (Var 1) (Var 0)).
Lemma point_rename q T n k a b u x y f : rename_formula f (point q T n k a b u x y)=
  point q (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f a) (rename_term f b)
    (rename_term f u) (rename_term f x) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,!fact_rename;cbn [map];rewrite next_rename;reflexivity. Qed.
Lemma point_subst q T n k a b u x y s : subst_formula s (point q T n k a b u x y)=
  point q (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s a) (subst_term s b)
    (subst_term s u) (subst_term s x) (subst_term s y).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;destruct q;reflexivity. Qed.
Lemma result_rename q W T k a b u f : rename_formula f (result q W T k a b u)=
  result q (rename_term f W) (rename_term f T) (rename_term f k) (rename_term f a)
    (rename_term f b) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G q W T k a b u x y (HE:derives G (Eq u (binary (tag q) x y)))
  (HA:derives G (fact T (Succ W) Shift [k;a;x])) (HB:derives G (fact T (Succ W) Shift [next q k;b;y])) :
  derives G (result q W T k a b u).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>y|_=>x end)).
  - intros [|[|z]] Hz;try lia;apply reflects;
      first [exact (field_bound G T (Succ W) Shift [next q k;b;y] 2 HB)|
        exact (field_bound G T (Succ W) Shift [k;a;x] 2 HA)].
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition branch_view G q W T k a b u :
  branch (clause q) G W T (Succ W) (invoke Shift [k;binary (tag q) a b;u]) (result q W T k a b u).
Proof.
  unfold branch;rewrite local_size;unfold raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;binary (tag q) a b;u] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;binary (tag q) a b;u] 1 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) T (Succ W) Shift
      [Var 0;binary (tag q) (Var 1) (Var 2);binary (tag q) (Var 3) (Var 4)]
      [k;binary (tag q) a b;u] 2 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q T (Succ W) (invoke Shift [k;binary (tag q) a b;u]) (here _ _)) as HA;
    pose proof (second_premise C q T (Succ W) (invoke Shift [k;binary (tag q) a b;u]) (here _ _)) as HB
  end.
  rewrite local_size in Hcut,HI,HO;cbn [nth] in Hcut,HI,HO;unfold up in HI;rewrite binary_rename in HI.
  eapply introduce;[apply symmetry;exact HO| |].
  - eapply transport;[|exact HA].
    split;[exact Hcut|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|exact HB].
    split;[apply next_equal;exact Hcut|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition node_view G q W T k a b u (HM:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Shift [k;binary (tag q) a b;u])) : derives G (result q W T k a b u).
Proof. eapply run;[|exact (invert G q W T (Succ W) k a b u HM HF)].
  split;[apply branch_view|exact tt]. Defined.
End ArithmeticShiftNodeView.
Print Assumptions ArithmeticShiftNodeView.node_view.
