(** Fixed constructor data together with the actual raw application of the
    single substitution at this occurrence. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRawExponentBudget ArithmeticRankStampShiftFrame ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame ArithmeticSourceModelWitnesses.
Module ArithmeticRankedSubstitutionRequest.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Record request G p r s k j m x u:=Request {
 node:state G p r s;
 cap:derives G (Le (s 0) (p 9));offset_depth:derives G (Le j (s 1));
 selected:derives G (chosen p (s 1) k (src r s) (stamp r s));argument:derives G (shifted p j x);
 substitution:derives G (replaced p k x (src r s) u);scope:derives G (scoped p m u)}.
Arguments node {G p r s k j m x u} _.
Arguments cap {G p r s k j m x u} _.
Arguments offset_depth {G p r s k j m x u} _.
Arguments selected {G p r s k j m x u} _.
Arguments argument {G p r s k j m x u} _.
Arguments substitution {G p r s k j m x u} _.
Arguments scope {G p r s k j m x u} _.
Definition open_input G p r s k j m x u (F:state G p r s) (H:derives G (input p (s 0) (s 1) (src r s) (stamp r s) k j m x u)):request G p r s k j m x u.
Proof. constructor;[exact F|eapply and_left;exact H|eapply and_left;eapply and_right;exact H|eapply and_left;do 2 eapply and_right;exact H|eapply and_left;do 3 eapply and_right;exact H|eapply and_left;do 4 eapply and_right;exact H|do 5 eapply and_right;exact H]. Defined.
Definition raw_input G p r s k j m x u (B:request G p r s k j m x u):derives G (input p (s 0) (s 1) (src r s) (stamp r s) k j m x u).
Proof. destruct B;repeat first [assumption|apply and_intro]. Defined.
Definition lift G p r s k j m x u K f (b:ext G K f) (F:request G p r s k j m x u):request K (ren f p) r (ren f s) (rename_term f k) (rename_term f j) (rename_term f m) (rename_term f x) (rename_term f u).
Proof. pose proof (b _ (raw_input _ _ _ _ _ _ _ _ _ F)) as i;rewrite input_rename,ArithmeticRankStampShiftFrame.source_rename,ArithmeticRankStampShiftFrame.stamp_rename in i;exact (open_input _ _ _ _ _ _ _ _ _ (move G p r s K f b (node F)) i). Defined.
Definition output G p r s m u:=derives G (ArithmeticRankedSubstitutionResult.output p m u (grade r s) (flag r)).
Lemma result_rename p r s m u f:rename_formula f (ArithmeticRankedSubstitutionResult.output p m u (grade r s) (flag r))=ArithmeticRankedSubstitutionResult.output (ren f p) (rename_term f m) (rename_term f u) (grade r (ren f s)) (flag r).
Proof. rewrite output_rename,ArithmeticRankStampShiftFrame.grade_rename,ArithmeticRankStampShiftFrame.flag_rename;reflexivity. Qed.
End ArithmeticRankedSubstitutionRequest.
Print Assumptions ArithmeticRankedSubstitutionRequest.lift.
