(** A variable certificate after deleting any declaration, in the fixed
    receiver of the lookup invariant. The stored index is a syntax code;
    comparisons and telescope lookups use its decoded numerical value. *)
From ManuscriptPassTelescope Require Export Survivors.
From ManuscriptPassDeleted Require SelectedLookup DeletedIndex.
From ManuscriptPassPreservation Require VariablePremises VariableCertificate.
From ManuscriptPassSubstitution Require GradeSplice.
From ManuscriptPassLabels Require CertificateLabels PairedVariable.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction HeadFacts.
From ManuscriptArithmeticPass Require Workspace.
From PTSrk.SelfConsistency Require Import ArithmeticIndexBump ArithmeticSubstitutionVariableValues
  ArithmeticFactTransport ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticWitnessAssignments
  ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticArgumentPruning
  ArithmeticPositiveClosureSyntax ArithmeticRelativeHornActions.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
(** Registers 0..11 are LookupBanks. The remaining registers carry the
    destination depth, old/new type and grade telescopes, cutoff, operand
    full/marks/type/grade, index, source type/grade, the three substituted
    outputs, the weakened operand proof, receiver tables and price base. *)
Definition pair (e:env) c s h T g := CertificateLabels.paired (e 31) (e 32) (e 29) (e 30)
  (e 12) (e 14) (e 16) c s h T g.
Definition result (e:env) := ArithmeticBoundedQuantifierBlocks.exists_block 1 (e 29)
  (pair (map_env (ArithmeticClauseFormula.up 1) e) (Var 0)
    (ArithmeticClauseFormula.up 1 (e 25)) (ArithmeticClauseFormula.up 1 (e 26))
    (ArithmeticClauseFormula.up 1 (e 27)) (ArithmeticClauseFormula.up 1 (e 24))).
Lemma pair_ren e c s h T g f : rename_formula f (pair e c s h T g) =
  pair (act f e) (rn f c) (rn f s) (rn f h) (rn f T) (rn f g).
Proof. unfold pair,CertificateLabels.paired,CertificateLabels.row,typed;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma result_ren e f : rename_formula f (result e) = result (act f e).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,pair_ren,!ArithmeticBoundedClauseSyntax.up_rename;
  unfold pair,map_env,act;rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma store G e c (h:derives G (pair e c (e 25) (e 26) (e 27) (e 24))) : derives G (result e).
Proof.
  eapply (ArithmeticWitnessAssignments.witnesses G 1 _ _ (fun _=>c));
    [intros;exact (Workspace.field _ _ _ _ _ 3 (and_left _ _ _ h))|].
  unfold pair,map_env,CertificateLabels.paired,typed,CertificateLabels.row;cbn [subst_formula];rewrite !fact_subst;
    cbn [map subst_term];rewrite !ArithmeticLocalAssignments.assign_up;exact h.
Qed.

Record site G (e:env) := {
  raw_banks : banks G e;
  six : derives G (TypingProgram.model (e 29) (e 11) (Succ (e 10)) (e 30));
  marks : derives G (CertificateLabels.model (e 31) (e 32));
  room : derives G (VariableCertificate.room (e 29) (e 10) (e 12) (e 14) (e 16) (e 24) (e 33));
  mark_room : derives G (Le (Workspace.price (e 33)) (e 31));
  wf : derives G (VariablePremises.wf (e 29) (e 30) (e 12) (e 14) (e 16));
  survivors : derives G (mapped e (e 17) (e 13) (e 14) (e 18));
  removed : derives G (SelectedLookup.invariant (e 0) (e 1) (e 10) (e 11) (e 17) (e 13) (e 20));
  grades : derives G (GradeSplice.mapped (e 33) (e 29) (e 30) (e 15) (e 16) (e 17) (e 21));
  operand : derives G (pair e (e 28) (e 18) (e 19) (e 20) (e 21));
  full_sub : derives G (rows e 10 Substitute [e 17;e 18;var (e 22);e 25]);
  mark_sub : derives G (rows e 10 Substitute [e 17;e 19;var (e 22);e 26]);
  type_sub : derives G (rows e 10 Substitute [e 17;e 18;e 23;e 27])
}.
Arguments raw_banks {_ _}. Arguments six {_ _}. Arguments marks {_ _}. Arguments room {_ _}.
Arguments mark_room {_ _}. Arguments wf {_ _}. Arguments survivors {_ _}. Arguments removed {_ _}.
Arguments grades {_ _}. Arguments operand {_ _}. Arguments full_sub {_ _}. Arguments mark_sub {_ _}. Arguments type_sub {_ _}.

Local Ltac choose H := first [exact (and_left _ _ _ H)|exact H|let r:=constr:(and_right _ _ _ H) in choose r].
Definition raw G e (p:site G e) := model_at (raw_banks p) 10 ltac:(simpl;tauto).
Definition grade_at G e i (p:site G e) (d:derives G (rows e 10 Natural [e 22;i])) :=
  GradeSplice.use G (e 33) (e 29) (e 30) (e 15) (e 16) (e 17) (e 21) i (e 24) (grades p)
    (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 d) (and_left _ _ _ (room p)))
    ltac:(pose proof (room p) as r;choose r).

Theorem surviving G e i j idx (p:site G e)
  (bump:derives G (ArithmeticIndexBump.bump (e 17) j i))
  (old:derives G (rows e 0 Lookup [e 13;i;e 23])) (grade:derives G (lookup (e 29) (e 30) (e 16) j (e 24)))
  (number:derives G (rows e 10 Natural [idx;j]))
  (fx:derives G (Eq (e 25) (var idx))) (fy:derives G (Eq (e 26) (var idx))) :
  derives G (result e).
Proof.
  pose (found:=Survivors.use _ _ _ _ _ _ _ _ _ _ (raw_banks p) (survivors p) bump old (type_sub p)).
  pose (c:=VariableCertificate.construct _ _ _ _ _ _ _ _ _ _ _ _ _ (six p) (room p) (wf p) grade number found).
  pose (lbl:=PairedVariable.mark_variable _ _ _ _ _ (marks p)
    (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 number) (and_left _ _ _ (room p))) (mark_room p)).
  apply (store _ _ (VariablePremises.proof_of idx)),and_intro.
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [e 12;e 14;e 16;VariablePremises.proof_of idx;var idx;e 27;e 24]);
      [repeat split;first [apply eq_reflexivity|exact (symmetry _ _ _ fx)|exact tt]|exact c].
  - eapply (ArithmeticFactTransport.transport _ _ _ _ [VariablePremises.proof_of idx;var idx]);
      [exact (eq_reflexivity _ _,(symmetry _ _ _ fy,tt))|exact lbl].
Qed.

Theorem below G e i (p:site G e) (side:derives G (Le (Succ i) (e 17)))
  (num:derives G (rows e 10 Natural [e 22;i])) (old:derives G (rows e 0 Lookup [e 13;i;e 23]))
  (g:derives G (lookup (e 29) (e 30) (e 15) i (e 24))) : derives G (result e).
Proof.
  eapply (surviving G e i i (e 22) p); [apply or_left,and_intro;[exact side|apply eq_reflexivity]|exact old| |exact num| |].
  - exact (imp_elim _ _ _ (imp_elim _ _ _ (and_left _ _ _ (grade_at _ _ _ p num)) side) g).
  - exact (ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _ (raw _ _ p) num side (full_sub p)).
  - exact (ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _ (raw _ _ p) num side (mark_sub p)).
Qed.

Theorem equal G e (p:site G e) (num:derives G (rows e 10 Natural [e 22;e 17]))
  (old:derives G (rows e 0 Lookup [e 13;e 17;e 23]))
  (g:derives G (lookup (e 29) (e 30) (e 15) (e 17) (e 24))) : derives G (result e).
Proof.
  pose (eqg:=imp_elim _ _ _ (and_left _ _ _ (and_right _ _ _ (grade_at _ _ _ p num))) g).
  pose (ins:=SelectedLookup.use _ _ _ _ _ _ _ _ _ (removed p) old).
  apply (store _ _ (e 28));eapply DeletedIndex.selected;[exact (raw _ _ p)|exact num|exact ins|
    exact (full_sub p)|exact (mark_sub p)|exact (type_sub p)|].
  apply and_intro;[|exact (and_right _ _ _ (operand p))].
  eapply (ArithmeticFactTransport.transport _ _ _ _ [e 12;e 14;e 16;e 28;e 18;e 20;e 21]);
    [repeat split;first [apply eq_reflexivity|exact (symmetry _ _ _ eqg)|exact tt]|exact (and_left _ _ _ (operand p))].
Qed.

Theorem above G e j idx (p:site G e) (side:derives G (Le (e 17) j))
  (num:derives G (rows e 10 Natural [e 22;Succ j])) (pred:derives G (rows e 10 Natural [idx;j]))
  (old:derives G (rows e 0 Lookup [e 13;Succ j;e 23]))
  (g:derives G (lookup (e 29) (e 30) (e 15) (Succ j) (e 24))) : derives G (result e).
Proof.
  eapply (surviving G e (Succ j) j idx p); [apply or_right,and_intro;[exact side|apply eq_reflexivity]|exact old| |exact pred| |].
  - pose (pt:=GradeSplice.use G (e 33) (e 29) (e 30) (e 15) (e 16) (e 17) (e 21) j (e 24) (grades p)
      (transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 pred) (and_left _ _ _ (room p)))
      ltac:(pose proof (room p) as r;choose r)).
    exact (imp_elim _ _ _ (imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ pt)) side) g).
  - exact (ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _ (raw _ _ p) num pred side (full_sub p)).
  - exact (ArithmeticSubstitutionVariableValues.above_value _ _ _ _ _ _ _ _ _ (raw _ _ p) num pred side (mark_sub p)).
Qed.
Print Assumptions below.
Print Assumptions equal.
Print Assumptions above.
