(** Allocate a single elementary workspace for arbitrarily many occurrences.
    Its two summands pay for the output stamp and all lifted arguments. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallEnvelope ArithmeticRankStampBudget ArithmeticRankedCapWidening ArithmeticRankStampShiftSupply ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionModels.
Module ArithmeticRankedSubstitutionBudget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame.
Local Abbreviation fs:=(nat->term).
Local Abbreviation one:=(Succ Zero).
Definition scalar (p:fs):=Succ(Add (p 0) (Add (p 7) (Add (p 9) (p 11)))).
Definition cost (p:fs) Va:=Add (ArithmeticRankStampBudget.carrier (scalar p) (p 7)) (ArithmeticRankStampShiftSupply.size (ArithmeticRankedCapWidening.cap Va (p 9)) (p 7)).
Definition table p Va Z i:=match i with 4=>cost p Va|5=>Z|8=>scalar p|_=>p i end.
Lemma cost_rename p Va f:rename_term f (cost p Va)=cost (ren f p) (rename_term f Va).
Proof. unfold cost;cbn [rename_term];rewrite carrier_rename,ArithmeticRankStampShiftSupply.size_rename,ArithmeticRankedCapWidening.cap_rename;reflexivity. Qed.
Lemma table_rename p Va Z f i:ren f (table p Va Z) i=table (ren f p) (rename_term f Va) (rename_term f Z) i.
Proof. destruct i as [|[|[|[|[|[|[|[|[|i]]]]]]]]];try reflexivity;apply cost_rename. Qed.
Definition numbers G p Va Z:derives G (sizes (table p Va Z)).
Proof.
 assert (leG:forall x y,derives G (Le x (Add x y))) by apply ArithmeticAdditionCancellation.extend_right.
 assert (geG:forall x y,derives G (Le y (Add x y))) by apply ArithmeticDigitBounds.extend_left.
 repeat apply and_intro.
 - apply successor_right,leG.
 - apply successor_right;eapply transitive;[apply leG|apply geG].
 - apply successor_right;eapply transitive;[apply leG|eapply transitive;apply geG].
 - apply successor_right;eapply transitive;[apply geG|eapply transitive;apply geG].
 - apply ArithmeticSuccessorDeductions.successor_monotone,zero.
Defined.
Definition flag_cases G p d n t l g h (M:derives G (model_at p)) (A:derives G (entry p d n t l g h)):derives G (Or (Eq h Zero) (Eq h one)).
Proof.
 eapply (invert G p d n t l g h);[exact M|exact A|]. intros K f m k s b ed en et el eg eh c o;destruct k as [[]|[]|[]];first [apply or_left,symmetry;exact eh|apply or_right,symmetry;exact eh].
Defined.
Definition graph p Va Z:=model (cost p Va) (p 6) (Succ(p 7)) Z.
Lemma graph_rename p Va Z f:rename_formula f (graph p Va Z)=graph (ren f p) (rename_term f Va) (rename_term f Z).
Proof. unfold graph;rewrite model_rename,cost_rename;reflexivity. Qed.
End ArithmeticRankedSubstitutionBudget.
Print Assumptions ArithmeticRankedSubstitutionBudget.numbers.
