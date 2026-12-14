(** The destination model sees both the raw substitution and the clock of
    its ReadN to the selected endpoint. Both output witnesses are bounded
    by its own normalized relation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticLocalAssignments ArithmeticWitnessAssignments
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticRelativeModelCarrier ArithmeticModelCarrier
 ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticGreedyResidualEndpoint ArithmeticConstructedStandardReadbackSyntax
 ArithmeticDiscreteOrder ArithmeticFusedZeroFrameWitnesses ArithmeticTypedSourcePackets ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticGreedyDestinationReceipt.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation subbed:=ArithmeticParallelPassViewSyntax.contracted.
Local Abbreviation sx:=ArithmeticConstructedStandardReadbackSyntax.syntax_bound.
Local Abbreviation nx:=ArithmeticConstructedStandardReadbackSyntax.normal_bound.
Local Abbreviation out:=ArithmeticConstructedStandardReadbackSyntax.package.
Definition matrix V R W N n t x u y d:=And (fact R (Succ V) Substitute [Zero;x;t;y]) (ArithmeticNormalizedFacts.fact N (Succ W) ArithmeticNormalizedProgram.ReadN [n;y;d;u]).
Definition receipt P n t x u:=exists_block 2 (normal_bound P) (matrix (up 2 (syntax_bound P)) (up 2 (syntax_table P)) (up 2 (normal_bound P))
 (up 2 (normal_table P)) (up 2 n) (up 2 t) (up 2 x) (up 2 u) (Var 1) (Var 0)).
Lemma matrix_ren V R W N n t x u y d f:rename_formula f (matrix V R W N n t x u y d)=matrix (rename_term f V) (rename_term f R) (rename_term f W) (rename_term f N)
 (rename_term f n) (rename_term f t) (rename_term f x) (rename_term f u) (rename_term f y) (rename_term f d).
Proof. unfold matrix;cbn [rename_formula];rewrite fact_rename,ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma matrix_sub V R W N n t x u y d f:subst_formula f (matrix V R W N n t x u y d)=matrix (subst_term f V) (subst_term f R) (subst_term f W) (subst_term f N)
 (subst_term f n) (subst_term f t) (subst_term f x) (subst_term f u) (subst_term f y) (subst_term f d).
Proof. unfold matrix;cbn [subst_formula];unfold ArithmeticNormalizedFacts.fact;rewrite !fact_subst;reflexivity. Qed.
Lemma receipt_ren P n t x u f:rename_formula f (receipt P n t x u)=receipt (rename_parameters f P) (rename_term f n) (rename_term f t) (rename_term f x) (rename_term f u).
Proof. unfold receipt;rewrite ArithmeticBoundedClauseSyntax.block_rename,matrix_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Definition pack G P n t x u y d (U:derives G (fact (syntax_table P) (Succ(syntax_bound P)) Substitute [Zero;x;t;y])) (H:derives G (read P n y d u)):
 derives G (receipt P n t x u).
Proof.
 eapply (ArithmeticWitnessAssignments.witnesses G 2 _ _ (fun i=>match i with 0=>d|_=>y end)).
 - intros [|[|i]] b;[| |lia];apply ArithmeticDiscreteOrder.reflects;first [exact (field_bound G _ _ _ [n;y;d;u] 2 H)|exact (field_bound G _ _ _ [n;y;d;u] 1 H)].
 - rewrite matrix_sub,!ArithmeticLocalAssignments.assign_up;apply and_intro;assumption.
Defined.
Definition from_package G P B n t x u y (MP:derives G (conditions P))
 (S:derives G (Le (sx B) (syntax_bound P))) (N:derives G (Le (nx B) (normal_bound P)))
 (U:derives G (fact (syntax_table P) (Succ(syntax_bound P)) Substitute [Zero;x;t;y])) (H:derives G (out B n y u)):derives G (receipt P n t x u).
Proof.
 eapply (eliminate 3 _);[|exact H];unfold raise;rewrite receipt_ren.
 match goal with |-derives (?A::?C) _=>pose proof (ArithmeticFusedZeroFrameWitnesses.raised 3 (ArithmeticConstructedStandardReadbackSyntax.storage B) G A) as m;pose proof (here C A) as h end.
 set (f:=fun i=>3+i);pose (P':=rename_parameters f P).
 pose proof (m _ MP) as mm;rewrite conditions_rename in mm.
 eapply (pack _ P' _ _ _ _ (up 3 y) (Var 0));[pose proof (m _ U) as z;rewrite fact_rename in z;exact z|].
 eapply (ArithmeticRelativeModelCarrier.two_model_fact _ (nx (up 3 B)) (normal_bound P') (sx (up 3 B)) (syntax_bound P') (Var 2) (syntax_table P') (Var 1) (normal_table P')).
 - pose proof (m _ N) as z;cbn [rename_formula] in z;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in z;exact z.
 - pose proof (m _ S) as z;cbn [rename_formula] in z;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in z;exact z.
 - eapply and_left;exact h. - exact (original_model _ _ mm). - eapply and_left;eapply and_right;exact h. - exact (normal_model _ _ mm). - do 2 eapply and_right;exact h.
Defined.
Theorem accept G P q B n t x u (MP:derives G (conditions P)) (M:derives G (ArithmeticParallelPassObservation.frame q))
 (Q:derives G (Le (q 2) (syntax_bound P))) (S0:derives G (Le (sx B) (syntax_bound P))) (N:derives G (Le (nx B) (normal_bound P)))
 (H:derives G (ArithmeticGreedyResidualEndpoint.result q B n t x u)):derives G (receipt P n t x u).
Proof.
 eapply ex_elim;[exact H|];unfold shift_formula;rewrite receipt_ren.
 match goal with |-derives (?A::?K) _=>assert (m:move G (A::K) S) by (intros F Y;apply under,renaming;exact Y);pose proof (here K A) as h end.
 pose (P':=rename_parameters S P);pose proof (m _ MP) as mp;rewrite conditions_rename in mp.
 eapply (from_package _ P' (shift_term B) _ _ _ _ (Var 0));[exact mp| | | |do 2 eapply and_right;exact h].
 - pose proof (m _ S0) as z;cbn [rename_formula] in z;rewrite ArithmeticConstructedStandardReadbackSyntax.syntax_bound_rename in z;exact z.
 - pose proof (m _ N) as z;cbn [rename_formula] in z;rewrite ArithmeticConstructedStandardReadbackSyntax.normal_bound_rename in z;exact z.
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term(q 2)) (syntax_bound P') (shift_term(q 1)) (syntax_table P'));[exact (m _ Q)|
 pose proof (m _ M) as z;rewrite ArithmeticParallelPassObservation.frame_rename in z;eapply and_left;exact z|exact (original_model _ _ mp)|eapply and_left;eapply and_right;exact h].
Qed.
End ArithmeticGreedyDestinationReceipt.
Print Assumptions ArithmeticGreedyDestinationReceipt.accept.
