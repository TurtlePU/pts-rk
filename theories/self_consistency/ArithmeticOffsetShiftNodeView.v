(** Recover both annotated children of an accepted auxiliary offset output. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticWitnessAssignments ArithmeticOffsetShiftProgram ArithmeticOffsetShiftCases
 ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.
Module ArithmeticOffsetShiftNodeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticRelativeHornSyntax.ArithmeticRelativeHornSyntax ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments.
Definition point q T n k d a b u x y:=And (Eq u (binary (tag q) x y))
 (And (fact T n Shift [k;d;a;x]) (fact T n Shift [next q k;d;b;y])).
Definition result q W T k d a b u:=exists_block 2 W
 (point q (up 2 T) (Succ (up 2 W)) (up 2 k) (up 2 d) (up 2 a) (up 2 b) (up 2 u) (Var 1) (Var 0)).
Lemma point_rename q T n k d a b u x y f : rename_formula f (point q T n k d a b u x y)=
 point q (rename_term f T) (rename_term f n) (rename_term f k) (rename_term f d) (rename_term f a) (rename_term f b)
 (rename_term f u) (rename_term f x) (rename_term f y).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,!fact_rename;cbn [map];rewrite next_rename;reflexivity. Qed.
Lemma point_subst q T n k d a b u x y s : subst_formula s (point q T n k d a b u x y)=
 point q (subst_term s T) (subst_term s n) (subst_term s k) (subst_term s d) (subst_term s a) (subst_term s b)
 (subst_term s u) (subst_term s x) (subst_term s y).
Proof. unfold point;cbn [subst_formula];rewrite !fact_subst;destruct q;reflexivity. Qed.
Lemma result_rename q W T k d a b u f : rename_formula f (result q W T k d a b u)=
 result q (rename_term f W) (rename_term f T) (rename_term f k) (rename_term f d) (rename_term f a) (rename_term f b) (rename_term f u).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G q W T k d a b u x y (HE:derives G (Eq u (binary (tag q) x y)))
 (HA:derives G (fact T (Succ W) Shift [k;d;a;x])) (HB:derives G (fact T (Succ W) Shift [next q k;d;b;y])) :
 derives G (result q W T k d a b u).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun z=>match z with 0=>y|_=>x end)).
 - intros [|[|z]] Hz;try lia;apply reflects;
   first [exact (field_bound G T (Succ W) Shift [next q k;d;b;y] 3 HB)|exact (field_bound G T (Succ W) Shift [k;d;a;x] 3 HA)].
 - rewrite point_subst;cbn [subst_term];rewrite !assign_up;apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Lemma node_size q : local_count (body (ArithmeticOffsetShiftProgram.node_rule q))=6.
Proof. destruct q;reflexivity. Qed.
Definition branch_view G q W R m T k d a b u :
 branch (ArithmeticOffsetShiftProgram.node_rule q) G W R m T (Succ W)
 (invoke Shift [k;d;binary (tag q) a b;u]) (result q W T k d a b u).
Proof.
 unfold branch;rewrite node_size;unfold raise;rewrite result_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) R m T (Succ W) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
 [k;d;binary (tag q) a b;u] 0 eq_refl (here _ _)) as HK;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) R m T (Succ W) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
 [k;d;binary (tag q) a b;u] 1 eq_refl (here _ _)) as HD;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) R m T (Succ W) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
 [k;d;binary (tag q) a b;u] 2 eq_refl (here _ _)) as HI;
 pose proof (argument C (ArithmeticOffsetShiftProgram.node_rule q) R m T (Succ W) Shift
 [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
 [k;d;binary (tag q) a b;u] 3 eq_refl (here _ _)) as HO;
 pose proof (recursive_premise C (ArithmeticOffsetShiftProgram.node_rule q) R m T (Succ W)
 (invoke Shift [k;d;binary (tag q) a b;u]) 0 Shift [Var 0;Var 1;Var 2;Var 4]
 ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as HA;
 pose proof (recursive_premise C (ArithmeticOffsetShiftProgram.node_rule q) R m T (Succ W)
 (invoke Shift [k;d;binary (tag q) a b;u]) 1 Shift [next q (Var 0);Var 1;Var 3;Var 5]
 ltac:(destruct q;cbn;lia) eq_refl (here _ _)) as HB end.
 rewrite node_size in HK,HD,HI,HO,HA,HB;cbn [nth up rename_term] in HK,HD;cbn [nth] in HI,HO;unfold up in HI;rewrite binary_rename in HI.
 eapply introduce;[apply symmetry;exact HO| |].
 - eapply transport;[|exact HA];split;[exact HK|split;[exact HD|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]].
 - eapply transport;[|exact HB];split;[apply next_equal;exact HK|split;[exact HD|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_view G q W R m T k d a b u (HM:derives G (ArithmeticOffsetShiftProgram.model W R m T (Succ W)))
 (HF:derives G (fact T (Succ W) Shift [k;d;binary (tag q) a b;u])) : derives G (result q W T k d a b u).
Proof. eapply run;[|exact (ArithmeticOffsetShiftCases.node_invert G q W R m T (Succ W) k d a b u HM HF)].
 split;[apply branch_view|exact tt]. Defined.
End ArithmeticOffsetShiftNodeView.
Print Assumptions ArithmeticOffsetShiftNodeView.node_view.
