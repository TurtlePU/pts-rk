(** When a normal body receives an atomic normal argument, ordinary
    substitution preserves both normal and atomic normal syntax. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds
  ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules ArithmeticClauseFormula ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
  ArithmeticUniversalBlocks ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram
  ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds ArithmeticHereditaryNormalSetup ArithmeticCallBounds.
Module ArithmeticWorkerBodyAtomicSyntax.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder
  ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticDigitBounds.ArithmeticDigitBounds
  ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
  ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticUniversalBlocks.ArithmeticUniversalBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticReadbackImageSyntax.ArithmeticReadbackImageSyntax ArithmeticNormalCallBounds.ArithmeticNormalCallBounds ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.

Definition fuel P:=Add (worker_bound P) (worker_bound P).
Definition seen mode P n t:=fact (normal_table P) (Succ (normal_bound P)) (slot (normal_op mode)) [n;t].
Definition scope P n t:=fact (syntax_table P) (Succ (syntax_bound P)) Scope [n;t].
Definition sub W R k x t u:=fact R (Succ W) Substitute [k;x;t;u].
Definition models P W R:=And (conditions P) (And (model W R (Succ W)) (Le W (worker_bound P))).
Lemma models_rename P W R f:rename_formula f (models P W R)=models (rename_parameters f P) (rename_term f W) (rename_term f R).
Proof. unfold models;cbn [rename_formula];rewrite conditions_rename,model_rename;reflexivity. Qed.
Definition point mode P W R t n k x u:=Imp (sub W R k x t u)
 (Imp (seen mode P (Succ n) t) (Imp (seen false P n x) (Imp (scope P n u)
 (Imp (Le (Add n t) (fuel P)) (seen mode P n u))))).
Definition at_code mode P W R t:=alls 4 (Add W (normal_bound P))
 (point mode (up_parameters 4 P) (up 4 W) (up 4 R) (up 4 t) (Var 3) (Var 2) (Var 1) (Var 0)).
Definition joint P W R t:=And (at_code false P W R t) (at_code true P W R t).
Definition property P W R:=joint (rename_parameters S P) (shift_term W) (shift_term R) (Var 0).
Lemma point_bounded mode P W R t n k x u:bounded (point mode P W R t n k x u).
Proof. unfold point;repeat apply bounded_imp;try apply fact_bounded;constructor. Qed.
Lemma joint_bounded P W R t:bounded (joint P W R t).
Proof. apply bounded_and;apply alls_bounded,point_bounded. Qed.
Lemma point_rename mode P W R t n k x u f:rename_formula f (point mode P W R t n k x u)=
 point mode (rename_parameters f P) (rename_term f W) (rename_term f R) (rename_term f t) (rename_term f n)
  (rename_term f k) (rename_term f x) (rename_term f u).
Proof. unfold point,sub,scope,seen,fuel;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma point_subst mode P W R t n k x u f:subst_formula f (point mode P W R t n k x u)=
 point mode (subst_parameters f P) (subst_term f W) (subst_term f R) (subst_term f t) (subst_term f n)
  (subst_term f k) (subst_term f x) (subst_term f u).
Proof. unfold point,sub,scope,seen,fuel;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma at_rename mode P W R t f:rename_formula f (at_code mode P W R t)=
 at_code mode (rename_parameters f P) (rename_term f W) (rename_term f R) (rename_term f t).
Proof. unfold at_code;rewrite all_block_rename,point_rename,up_parameters_rename,!up_rename;reflexivity. Qed.
Lemma at_subst mode P W R t f:subst_formula f (at_code mode P W R t)=
 at_code mode (subst_parameters f P) (subst_term f W) (subst_term f R) (subst_term f t).
Proof. unfold at_code;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,up_parameters_subst,!lifted_up;reflexivity. Qed.
Lemma joint_subst P W R t f:subst_formula f (joint P W R t)=
 joint (subst_parameters f P) (subst_term f W) (subst_term f R) (subst_term f t).
Proof. unfold joint;cbn [subst_formula];rewrite !at_subst;reflexivity. Qed.
Lemma property_inst P W R t:inst t (property P W R)=joint P W R t.
Proof. unfold property,inst;rewrite joint_subst,parameters_inst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename P W R f:rename_formula (lift_rename f) (property P W R)=
 property (rename_parameters f P) (rename_term f W) (rename_term f R).
Proof. unfold property,joint;cbn [rename_formula];rewrite !at_rename,parameters_shift,!rename_shift;reflexivity. Qed.
Lemma past_property P W R:past (property P W R)=before (property (rename_parameters S P) (shift_term W) (shift_term R)) (Var 0).
Proof. unfold past,ArithmeticInductionSyntax.insert;rewrite property_rename;reflexivity. Qed.
Definition available G mode P W R t a (I:derives G (before (property P W R) t)) (B:derives G (Le (Succ a) t)):
 derives G (at_code mode P W R a).
Proof. pose proof (use_row G _ t a I B) as H;rewrite property_inst in H.
 destruct mode;[eapply and_right|eapply and_left];exact H. Defined.
Definition use G mode P W R t n k x u (I:derives G (at_code mode P W R t))
 (F:derives G (sub W R k x t u)) (N:derives G (seen mode P (Succ n) t))
 (A:derives G (seen false P n x)) (S:derives G (scope P n u)) (B:derives G (Le (Add n t) (fuel P))) :
 derives G (seen mode P n u).
Proof.
 pose (a:=fun j=>match j with 0=>u|1=>x|2=>k|_=>n end).
 assert (lim:forall j,j<4->derives G (Le (a j) (Add W (normal_bound P)))).
 { intros [|[|[|[|j]]]] Hj;try lia;unfold a.
   all: first [eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Substitute [k;x;t;u] 3 F)|apply extend_right]|
               eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Substitute [k;x;t;u] 1 F)|apply extend_right]|
               eapply transitive;[apply reflects;exact (field_bound G R (Succ W) Substitute [k;x;t;u] 0 F)|apply extend_right]|
               eapply transitive;[apply reflects;exact (field_bound G (normal_table P) (Succ (normal_bound P)) Maximum [n;x] 0 A)|apply extend_left]]. }
 pose proof (assigned 4 G _ _ a lim I) as H;rewrite point_subst,parameters_assign,!assign_up in H.
 exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ H F) N) A) S) B).
Defined.
End ArithmeticWorkerBodyAtomicSyntax.
