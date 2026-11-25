(** One finite certificate table over the completion checker for every
    cutoff and argument occurring in the three accepted computations. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseRenaming
 ArithmeticClauseFormula ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticStructuralCallBounds ArithmeticDigitBounds ArithmeticAdditionCancellation
 ArithmeticEnvironmentMapSetup ArithmeticFusedIndexedNestedRelation.
Module ArithmeticFusedIndexedNestedSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Module L:=ArithmeticFusedIndexedNestedRelation.ArithmeticFusedIndexedNestedRelation.
Record parameters:=Parameters { core:M.parameters; table:term; seed:term }.
Definition action f P:=Parameters (M.map_parameters f (core P)) (f (table P)) (f (seed P)).
Definition rename_parameters f:=action (rename_term f).
Definition subst_parameters f:=action (subst_term f).
Definition up_parameters n:=rename_parameters (fun i=>n+i).
Lemma action_comp f g P:action f (action g P)=action (fun t=>f (g t)) P.
Proof. destruct P;unfold action;cbn [table core seed];rewrite M.map_parameters_compose;reflexivity. Qed.
Lemma action_ext P f g (same:forall t,f t=g t):action f P=action g P.
Proof. unfold action;f_equal;[apply M.map_parameters_ext| |];apply same. Qed.
Lemma action_id P:action (fun t=>t) P=P.
Proof. destruct P;unfold action;cbn [table core seed];rewrite M.map_parameters_identity;reflexivity. Qed.
Lemma up_parameters_rename n P f:rename_parameters (lift_many n f) (up_parameters n P)=up_parameters n (rename_parameters f P).
Proof. unfold up_parameters,rename_parameters;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma up_parameters_subst n P f:subst_parameters (ArithmeticGroundHornSyntax.lifts n f) (up_parameters n P)=up_parameters n (subst_parameters f P).
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma parameters_shift P f:rename_parameters (lift_rename f) (rename_parameters Datatypes.S P)=rename_parameters Datatypes.S (rename_parameters f P).
Proof. unfold rename_parameters;rewrite !action_comp;apply action_ext;intro t;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma parameters_inst P t:subst_parameters (replace_zero t) (rename_parameters Datatypes.S P)=P.
Proof. unfold rename_parameters,subst_parameters;rewrite action_comp;rewrite <-(action_id P) at 2;apply action_ext;intro x;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma parameters_assign n P a:subst_parameters (ArithmeticLocalAssignments.assign n a) (up_parameters n P)=P.
Proof. unfold up_parameters,rename_parameters,subst_parameters;rewrite action_comp;rewrite <-(action_id P) at 2;apply action_ext;intro x;apply ArithmeticLocalAssignments.assign_up. Qed.

Definition width P:=M.worker_bound (core P).
Definition box P:=Add (width P) (M.completion_bound (core P)).
Definition limit P:=L.query (box P) (box P) (box P) (box P).
Definition graph P:=L.model (limit P) (M.completion_table (core P)) (Succ (M.completion_bound (core P))) (table P) (Succ (limit P)).
Definition conditions P:=And (M.conditions (core P)) (And (graph P) (Le (seed P) (box P))).
Definition related P d w E F:=L.fact (table P) (Succ (limit P)) d w E F.
Lemma limit_ren P f:rename_term f (limit P)=limit (rename_parameters f P).
Proof. unfold limit;rewrite L.query_rename;reflexivity. Qed.
Lemma limit_sub P f:subst_term f (limit P)=limit (subst_parameters f P).
Proof. unfold limit;rewrite L.query_subst;reflexivity. Qed.
Lemma cond_ren P f:rename_formula f (conditions P)=conditions (rename_parameters f P).
Proof. unfold conditions,graph;cbn [rename_formula];rewrite M.conditions_rename,L.model_rename;cbn [rename_term];rewrite limit_ren;reflexivity. Qed.
Lemma rel_ren P d w E F f:rename_formula f (related P d w E F)=
 related (rename_parameters f P) (rename_term f d) (rename_term f w) (rename_term f E) (rename_term f F).
Proof. unfold related;rewrite L.fact_rename;cbn [rename_term];rewrite limit_ren;reflexivity. Qed.
Lemma rel_sub P d w E F f:subst_formula f (related P d w E F)=
 related (subst_parameters f P) (subst_term f d) (subst_term f w) (subst_term f E) (subst_term f F).
Proof. unfold related;rewrite L.fact_subst;cbn [subst_term];rewrite limit_sub;reflexivity. Qed.
Definition head_bound G P j w E F (a:derives G (Le j (width P))) (b:derives G (Le w (box P)))
 (c:derives G (Le E (width P))) (d:derives G (Le F (width P))):derives G (Le (L.query j w E F) (limit P)).
Proof.
 assert (small:derives G (Le (width P) (box P))) by apply ArithmeticAdditionCancellation.extend_right.
 unfold limit,L.query,ArithmeticCheckerProgram.invoke.
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply reflexive|].
 do 4 (apply ArithmeticStructuralCallBounds.pair_monotone;[first [assumption|eapply transitive;[eassumption|exact small]]|]);apply reflexive.
Defined.
End ArithmeticFusedIndexedNestedSetup.
Print Assumptions ArithmeticFusedIndexedNestedSetup.head_bound.
