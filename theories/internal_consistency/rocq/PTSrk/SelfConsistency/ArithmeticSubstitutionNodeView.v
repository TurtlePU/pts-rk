(** Original substitution exposes both annotated output children and the
    genuine binder replacement link inside one bounded existential. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticHornCases ArithmeticClauseArguments
  ArithmeticBinaryConstructors ArithmeticSubstitutionBinaryConstructors ArithmeticWitnessAssignments.
Module ArithmeticSubstitutionNodeView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
  ArithmeticSubstitutionBinaryConstructors.ArithmeticSubstitutionBinaryConstructors.
Definition point q T n j u a b s x y v:=And (Eq s (binary (tag q) x y))
  (And (link q T n u v) (And (fact T n Substitute [j;u;a;x]) (fact T n Substitute [next q j;v;b;y]))).
Definition result q W T j u a b s:=exists_block 3 W
  (point q (up 3 T) (Succ (up 3 W)) (up 3 j) (up 3 u) (up 3 a) (up 3 b) (up 3 s) (Var 2) (Var 1) (Var 0)).
Lemma link_subst q T n v w f : subst_formula f (link q T n v w)=
  link q (subst_term f T) (subst_term f n) (subst_term f v) (subst_term f w).
Proof. destruct q;cbn [link];try rewrite fact_subst;reflexivity. Qed.
Lemma point_rename q T n j u a b s x y v f : rename_formula f (point q T n j u a b s x y v)=
  point q (rename_term f T) (rename_term f n) (rename_term f j) (rename_term f u) (rename_term f a) (rename_term f b)
    (rename_term f s) (rename_term f x) (rename_term f y) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite binary_rename,link_rename,!fact_rename;cbn [map];rewrite next_rename;reflexivity. Qed.
Lemma point_subst q T n j u a b s x y v f : subst_formula f (point q T n j u a b s x y v)=
  point q (subst_term f T) (subst_term f n) (subst_term f j) (subst_term f u) (subst_term f a) (subst_term f b)
    (subst_term f s) (subst_term f x) (subst_term f y) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite link_subst,!fact_subst;destruct q;reflexivity. Qed.
Lemma result_rename q W T j u a b s f : rename_formula f (result q W T j u a b s)=
  result q (rename_term f W) (rename_term f T) (rename_term f j) (rename_term f u) (rename_term f a)
    (rename_term f b) (rename_term f s).
Proof. unfold result;rewrite block_rename,point_rename;cbn [rename_term];rewrite !up_rename;
  cbn [lift_many lift_rename];reflexivity. Qed.
Definition introduce G q W T j u a b s x y v (HE:derives G (Eq s (binary (tag q) x y)))
  (HL:derives G (link q T (Succ W) u v))
  (HA:derives G (fact T (Succ W) Substitute [j;u;a;x]))
  (HB:derives G (fact T (Succ W) Substitute [next q j;v;b;y])) : derives G (result q W T j u a b s).
Proof.
  unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun z=>match z with 0=>v|1=>y|_=>x end)).
  - intros [|[|[|z]]] Hz;try lia;apply reflects;
      first [exact (field_bound G T (Succ W) Substitute [next q j;v;b;y] 1 HB)|
        exact (field_bound G T (Succ W) Substitute [next q j;v;b;y] 3 HB)|
        exact (field_bound G T (Succ W) Substitute [j;u;a;x] 3 HA)].
  - rewrite point_subst;cbn [subst_term];rewrite !assign_up.
    apply and_intro;[exact HE|apply and_intro;[exact HL|apply and_intro;assumption]].
Defined.
Definition branch_view G q W T j u a b s :
  branch (clause q) G W T (Succ W) (invoke Substitute [j;u;binary (tag q) a b;s]) (result q W T j u a b s).
Proof.
  unfold branch;rewrite local_size;unfold raise;rewrite result_rename.
  match goal with |-derives ?C _=>
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [j;u;binary (tag q) a b;s] 0 (head_exact q) (here _ _)) as Hcut;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [j;u;binary (tag q) a b;s] 1 (head_exact q) (here _ _)) as Hrepl;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [j;u;binary (tag q) a b;s] 2 (head_exact q) (here _ _)) as HI;
    pose proof (argument C (clause q) T (Succ W) Substitute
      [Var 0;Var 1;binary (tag q) (Var 2) (Var 3);binary (tag q) (Var 4) (Var 5)]
      [j;u;binary (tag q) a b;s] 3 (head_exact q) (here _ _)) as HO;
    pose proof (first_premise C q T (Succ W) (invoke Substitute [j;u;binary (tag q) a b;s]) (here _ _)) as HA;
    pose proof (second_premise C q T (Succ W) (invoke Substitute [j;u;binary (tag q) a b;s]) (here _ _)) as HB;
    pose proof (link_premise C q T (Succ W) (invoke Substitute [j;u;binary (tag q) a b;s]) (here _ _)) as HL
  end.
  rewrite local_size in Hcut,Hrepl,HI,HO,HA,HB,HL;cbn [nth] in Hcut,Hrepl,HI,HO;unfold up in HI;rewrite binary_rename in HI.
  eapply introduce;[apply symmetry;exact HO| | |].
  - eapply link_equal;[exact Hrepl|apply eq_reflexivity|exact HL].
  - eapply transport;[|exact HA].
    split;[exact Hcut|split;[exact Hrepl|split;[eapply binary_first;exact HI|split;[apply eq_reflexivity|exact tt]]]].
  - eapply transport;[|exact HB].
    split;[apply next_equal;exact Hcut|split;[apply eq_reflexivity|split;[eapply binary_second;exact HI|split;[apply eq_reflexivity|exact tt]]]].
Defined.
Definition node_view G q W T j u a b s (HM:derives G (model W T (Succ W)))
  (HF:derives G (fact T (Succ W) Substitute [j;u;binary (tag q) a b;s])) : derives G (result q W T j u a b s).
Proof. eapply run;[|exact (invert G q W T (Succ W) j u a b s HM HF)].
  split;[apply branch_view|exact tt]. Defined.
End ArithmeticSubstitutionNodeView.
Print Assumptions ArithmeticSubstitutionNodeView.node_view.
