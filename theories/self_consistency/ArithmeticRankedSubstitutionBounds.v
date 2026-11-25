(** Input-field and destination-query bounds for every substitution branch. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticClauseRenaming ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallBounds ArithmeticFactTransport ArithmeticRankStampBudget ArithmeticSourceModelWitnesses ArithmeticOffsetShiftProgram ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.
Module ArithmeticRankedSubstitutionBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankedSubstitutionResult.ArithmeticRankedSubstitutionResult ArithmeticRankedSubstitutionSyntax.ArithmeticRankedSubstitutionSyntax ArithmeticRankedSubstitutionFrame.ArithmeticRankedSubstitutionFrame.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Definition scope_bound G p m u i (C:derives G (scoped p m u)):derives G (Le (nth i [m;u] Zero) (p 7)).
Proof. apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ (p 7)) Scope [m;u] i C). Defined.
Definition scope_size G p m u i (R:resources G p) (C:derives G (scoped p m u)):derives G (Le (nth i [m;u] Zero) (p 8)).
Proof. eapply transitive;[exact (scope_bound _ _ _ _ i C)|eapply and_left;eapply and_right;exact (numeric R)]. Defined.
Definition fixed G p k s i (F:state G p k s):derives G (Le (nth i [s 0;s 1;src k s;stamp k s;grade k s;flag k] Zero) (p 8)).
Proof. eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 0)) Context [s 0;s 1;src k s;stamp k s;grade k s;flag k] i (source F))|eapply and_left;exact (numeric (setup F))]. Defined.
Definition head G p m u l g h (R:resources G p) (C:derives G (scoped p m u)) (L:derives G (fits (p 8) u l)) (B:derives G (Le g (p 8))) (H:derives G (Le h (p 8))):derives G (Le (query (p 9) m u l g h) (p 4)).
Proof. eapply transitive;[|exact (capacity R)]. eapply ArithmeticRankStampBudget.query_bound;[eapply and_left;do 2 eapply and_right;exact (numeric R)|exact (scope_size _ _ _ _ 0 R C)|exact (scope_size _ _ _ _ 1 R C)|exact (scope_bound _ _ _ _ 1 C)|exact L|exact B|exact H]. Defined.
Definition base G p (R:resources G p):derives G (Le (p 8) (p 4)).
Proof.
 eapply transitive;[exact (ArithmeticCallBounds.call_field G Context [Zero;Zero;Zero;p 8;Zero;Zero] 3)|];eapply transitive;[|exact (capacity R)].
 apply ArithmeticRankStampBudget.query_bound;try apply zero;apply ArithmeticRankStampBudget.field,reflexive.
Defined.
Definition scope_eq G p m u v (E:derives G (Eq u v)) (C:derives G (scoped p m u)):derives G (scoped p m v).
Proof. eapply ArithmeticFactTransport.transport;[|exact C];split;[apply eq_reflexivity|split;[exact E|exact tt]]. Defined.
Definition image_now G p j m x (R:resources G p) (H:derives G (shifted p j x)) (C:derives G (scoped p m x)):derives G (image p m x).
Proof.
 set (f:=fun i:nat=>i);assert (v:ArithmeticSourceModelWitnesses.extends G G f) by (intros A a;unfold f;rewrite ArithmeticInductionSyntax.rename_identity;exact a).
 assert (i:derives G (shifted (ren f p) j x)) by (unfold shifted,ren,f;rewrite !ArithmeticClauseRenaming.term_identity;exact H).
 assert (s:derives G (scoped (ren f p) m x)) by (unfold scoped,ren,f;rewrite !ArithmeticClauseRenaming.term_identity;exact C).
 pose proof (get_argument R G f v j m x i s) as a;unfold image,ren,f in a;rewrite !ArithmeticClauseRenaming.term_identity in a;exact a.
Defined.
Definition next_now G p j x y (R:resources G p) (J:derives G (Le (Succ j) (p 0))) (I:derives G (shifted p j x)) (S:derives G (ArithmeticCheckerFacts.fact (p 14) (Succ(p 13)) Shift [Zero;x;y])):derives G (shifted p (Succ j) y).
Proof.
 set (f:=fun i:nat=>i);assert (v:ArithmeticSourceModelWitnesses.extends G G f) by (intros A a;unfold f;rewrite ArithmeticInductionSyntax.rename_identity;exact a).
 assert (j0:derives G (Le (Succ j) (ren f p 0))) by (unfold ren,f;rewrite ArithmeticClauseRenaming.term_identity;exact J).
 assert (i:derives G (shifted (ren f p) j x)) by (unfold shifted,ren,f;rewrite !ArithmeticClauseRenaming.term_identity;exact I).
 assert (s:derives G (ArithmeticCheckerFacts.fact (ren f p 14) (Succ(ren f p 13)) Shift [Zero;x;y])) by (unfold ren,f;rewrite !ArithmeticClauseRenaming.term_identity;exact S).
 pose proof (next_argument R G f v j x y j0 i s) as a;unfold shifted,ren,f in a;rewrite !ArithmeticClauseRenaming.term_identity in a;exact a.
Defined.
End ArithmeticRankedSubstitutionBounds.
Print Assumptions ArithmeticRankedSubstitutionBounds.head.
