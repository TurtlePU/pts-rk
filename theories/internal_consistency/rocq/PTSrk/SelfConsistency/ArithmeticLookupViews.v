(** Bounded zero/successor views of original Lookup. Both the selected
    parent lookup and its enclosing Shift remain literal guarded facts. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution
  ArithmeticLocalAssignments ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornProofs ArithmeticHornCases
  ArithmeticClauseArguments ArithmeticClauseAssignments ArithmeticFactTransport ArithmeticLookupCases.
Module ArithmeticLookupViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
  ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockSubstitution.ArithmeticBoundedBlockSubstitution
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornProofs.ArithmeticHornProofs
  ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticLookupCases.ArithmeticLookupCases.
Import ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticClauseAssignments.ArithmeticClauseAssignments.
Definition zero_point R r A i u:=And (Eq i Zero) (fact R r Shift [Zero;A;u]).
Definition successor_point R r D i u j t:=And (Eq i (Succ j))
  (And (fact R r Lookup [D;j;t]) (fact R r Shift [Zero;t;u])).
Definition successor_view B R D i u:=exists_block 2 B
  (successor_point (up 2 R) (Succ (up 2 B)) (up 2 D) (up 2 i) (up 2 u) (Var 0) (Var 1)).
Definition view B R D A i u:=Or (zero_point R (Succ B) A i u) (successor_view B R D i u).
Lemma zero_point_rename R r A i u f : rename_formula f (zero_point R r A i u)=
  zero_point (rename_term f R) (rename_term f r) (rename_term f A) (rename_term f i) (rename_term f u).
Proof. unfold zero_point;cbn [rename_formula];rewrite fact_rename;reflexivity. Qed.
Lemma successor_point_rename R r D i u j t f : rename_formula f (successor_point R r D i u j t)=
  successor_point (rename_term f R) (rename_term f r) (rename_term f D) (rename_term f i) (rename_term f u) (rename_term f j) (rename_term f t).
Proof. unfold successor_point;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma successor_point_subst R r D i u j t f : subst_formula f (successor_point R r D i u j t)=
  successor_point (subst_term f R) (subst_term f r) (subst_term f D) (subst_term f i) (subst_term f u) (subst_term f j) (subst_term f t).
Proof. unfold successor_point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma successor_view_rename B R D i u f : rename_formula f (successor_view B R D i u)=
  successor_view (rename_term f B) (rename_term f R) (rename_term f D) (rename_term f i) (rename_term f u).
Proof. unfold successor_view;rewrite block_rename,successor_point_rename,!up_rename;cbn [rename_term lift_many lift_rename];unfold up;rewrite !rename_term_comp;reflexivity. Qed.
Lemma view_rename B R D A i u f : rename_formula f (view B R D A i u)=
  view (rename_term f B) (rename_term f R) (rename_term f D) (rename_term f A) (rename_term f i) (rename_term f u).
Proof. unfold view;cbn [rename_formula];rewrite zero_point_rename,successor_view_rename;reflexivity. Qed.
Definition introduce_successor G B R D A i u j t (HJ:derives G (Le j B)) (HT:derives G (Le t B))
  (HE:derives G (Eq i (Succ j))) (HL:derives G (fact R (Succ B) Lookup [D;j;t]))
  (HS:derives G (fact R (Succ B) Shift [Zero;t;u])) : derives G (view B R D A i u).
Proof.
  apply or_right;pose (f:=fun z=>match z with 0=>j|_=>t end).
  unfold successor_view;rewrite <-(tail_formula 2 f (exists_block 2 B
    (successor_point (up 2 R) (Succ (up 2 B)) (up 2 D) (up 2 i) (up 2 u) (Var 0) (Var 1)))).
  apply ArithmeticBoundedBlockSubstitution.introduce.
  - intros [|[|z]] Hz;try lia;rewrite tail_term,assign_before by lia;first [exact HJ|exact HT].
  - rewrite successor_point_subst;cbn [subst_term];rewrite !assign_up;cbn [assign extend f].
    apply and_intro;[exact HE|apply and_intro;assumption].
Defined.
Definition zero_step G B R D A i u :
  branch lookup_zero G B R (Succ B) (invoke Lookup [binary GExtend D A;i;u]) (view B R D A i u).
Proof.
  unfold branch,raise;rewrite view_rename;apply or_left.
  match goal with |-derives ?C _=>
    pose proof (details C false R (Succ B) D A i u (here _ _)) as HD;
    pose proof (shift_premise C false R (Succ B) (invoke Lookup [binary GExtend D A;i;u]) (here _ _)) as HS
  end.
  apply and_intro;[apply symmetry;eapply and_left;eapply and_right;eapply and_right;exact HD|].
  eapply transport;[|exact HS].
  split;[apply eq_reflexivity|split;[eapply and_left;eapply and_right;exact HD|split;[eapply and_right;eapply and_right;eapply and_right;exact HD|exact tt]]].
Defined.
Definition successor_step G B R D A i u :
  branch lookup_successor G B R (Succ B) (invoke Lookup [binary GExtend D A;i;u]) (view B R D A i u).
Proof.
  unfold branch,raise;rewrite view_rename.
  match goal with |-derives ?C _=>
    pose proof (details C true R (Succ B) D A i u (here _ _)) as HD;
    pose proof (lookup_premise C R (Succ B) (invoke Lookup [binary GExtend D A;i;u]) (here _ _)) as HL;
    pose proof (shift_premise C true R (Succ B) (invoke Lookup [binary GExtend D A;i;u]) (here _ _)) as HS
  end.
  eapply (introduce_successor _ _ _ _ _ _ _ (Var 2) (Var 3)).
  - apply under;exact (variable_bound 5 B G 2 ltac:(lia)).
  - apply under;exact (variable_bound 5 B G 3 ltac:(lia)).
  - apply symmetry;eapply and_left;eapply and_right;eapply and_right;exact HD.
  - eapply transport;[|exact HL].
    split;[eapply and_left;exact HD|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
  - eapply transport;[|exact HS].
    split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_right;eapply and_right;eapply and_right;exact HD|exact tt]]].
Defined.
Definition lookup_view G B R D A i u (HM:derives G (model B R (Succ B)))
  (HF:derives G (fact R (Succ B) Lookup [binary GExtend D A;i;u])) : derives G (view B R D A i u).
Proof.
  eapply checker;[|exact HM|eapply and_left;exact HF|eapply and_right;exact HF].
  change (branches [lookup_zero;lookup_successor] G B R (Succ B) (invoke Lookup [binary GExtend D A;i;u]) (view B R D A i u)).
  split;[apply zero_step|split;[apply successor_step|exact tt]].
Defined.
End ArithmeticLookupViews.
Print Assumptions ArithmeticLookupViews.lookup_view.
