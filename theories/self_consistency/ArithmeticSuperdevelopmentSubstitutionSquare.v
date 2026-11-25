(** The simultaneous substitution property used at a contracted head in the
    triangle. Sources, destinations and depth lie in an explicit input box.
    The conclusion is a single optional pass in the shared table. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticWorkerBodyParallelProgram ArithmeticSuperdevelopmentBinder.
Module ArithmeticSuperdevelopmentSubstitutionSquare.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation pass:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation optional:=ArithmeticSuperdevelopmentBinder.observed.
Definition point W D R m n b c x y u v:=Imp (optional W D (Succ n) b c) (Imp (pass W D n x y)
 (Imp (fact R m Substitute [Zero;x;b;u]) (Imp (fact R m Substitute [Zero;y;c;v]) (pass W D n u v)))).
Definition square W D R m L:=alls 7 L (point (up 7 W) (up 7 D) (up 7 R) (up 7 m) (Var 6) (Var 5) (Var 4) (Var 3) (Var 2) (Var 1) (Var 0)).
Lemma point_rename W D R m n b c x y u v f:rename_formula f (point W D R m n b c x y u v)=point (rename_term f W) (rename_term f D) (rename_term f R) (rename_term f m) (rename_term f n) (rename_term f b) (rename_term f c) (rename_term f x) (rename_term f y) (rename_term f u) (rename_term f v).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticSuperdevelopmentBinder.observed_rename,!ArithmeticWorkerBodyParallelProgram.pass_rename,!fact_rename;reflexivity. Qed.
Lemma point_subst W D R m n b c x y u v f:subst_formula f (point W D R m n b c x y u v)=point (subst_term f W) (subst_term f D) (subst_term f R) (subst_term f m) (subst_term f n) (subst_term f b) (subst_term f c) (subst_term f x) (subst_term f y) (subst_term f u) (subst_term f v).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticSuperdevelopmentBinder.observed_subst,!ArithmeticWorkerBodyParallelProgram.pass_subst,!fact_subst;reflexivity. Qed.
Lemma square_rename W D R m L f:rename_formula f (square W D R m L)=square (rename_term f W) (rename_term f D) (rename_term f R) (rename_term f m) (rename_term f L).
Proof. unfold square;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma square_bounded W D R m L:bounded (square W D R m L).
Proof. apply alls_bounded;unfold point,optional;repeat first [apply bounded_imp|apply bounded_or|apply fact_bounded|constructor]. Qed.
Definition fields G L (xs:list term):=forall i,i<length xs->derives G (Le (nth i xs Zero) L).
Definition use G W D R m L n b c x y u v (S:derives G (square W D R m L)) (H:fields G L [v;u;y;x;c;b;n])
 (B:derives G (optional W D (Succ n) b c)) (X:derives G (pass W D n x y))
 (U:derives G (fact R m Substitute [Zero;x;b;u])) (V:derives G (fact R m Substitute [Zero;y;c;v])):derives G (pass W D n u v).
Proof.
 pose (a:=fun i=>nth i [v;u;y;x;c;b;n] Zero).
 pose proof (assigned 7 G L _ a H S) as P;rewrite point_subst,!assign_up in P.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ P B) X) U) V).
Defined.
End ArithmeticSuperdevelopmentSubstitutionSquare.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionSquare.use.
