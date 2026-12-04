(** The finite least-graph invariant retains the literal output while replacing the graph by a source-sized model. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets
 ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticWorkerBodyParallelProgram ArithmeticMembershipInterpretation ArithmeticFiniteRelationInduction ArithmeticPrefixRules.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceSuperReplayData ArithmeticParallelPassBounds.
Module ArithmeticTypedSourceSuperReplayInvariant.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments ArithmeticCallSyntax.ArithmeticCallSyntax
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallArguments.ArithmeticCallArguments
 ArithmeticFiniteComprehension.ArithmeticFiniteComprehension ArithmeticFiniteSets.ArithmeticFiniteSets ArithmeticFiniteSetActions.ArithmeticFiniteSetActions.

Local Abbreviation query:=ArithmeticWorkerBodyParallelProgram.query.
Local Abbreviation reach:=ArithmeticWorkerBodyParallelProgram.pass.
Local Abbreviation prop:=ArithmeticTypedSourceSuperReplayData.property.
Local Abbreviation act:=ArithmeticParallelPassBounds.acted.
Local Abbreviation sub f p:=(fun j=>subst_term f (p j)).
Definition point w p Z x n t v:=Imp (Eq x (query n t v)) (prop w p Z n t v).
Definition entry V w p Z x:=alls 3 V (point (up 3 w) (act (fun i=>3+i) p) (up 3 Z) (up 3 x) (Var 2) (Var 1) (Var 0)).
Definition property V w p Z:=entry (shift_term V) (shift_term w) (act Datatypes.S p) (shift_term Z) (Var 0).
Definition candidate V w p Z Q:=realizes (property V w p Z) Q (Succ V).
Lemma point_rename w p Z x n t v f:rename_formula f (point w p Z x n t v)=point (rename_term f w) (act f p) (rename_term f Z) (rename_term f x) (rename_term f n) (rename_term f t) (rename_term f v).
Proof. unfold point,query;cbn [rename_formula];rewrite invoke_rename,ArithmeticTypedSourceSuperReplayData.prop_rename;reflexivity. Qed.
Lemma point_subst w p Z x n t v f:subst_formula f (point w p Z x n t v)=point (subst_term f w) (sub f p) (subst_term f Z) (subst_term f x) (subst_term f n) (subst_term f t) (subst_term f v).
Proof. unfold point,query;cbn [subst_formula];rewrite invoke_subst,ArithmeticTypedSourceSuperReplayData.prop_subst;reflexivity. Qed.
Lemma point_ext w p q Z x n t v (E:forall j,p j=q j):point w p Z x n t v=point w q Z x n t v.
Proof. unfold point;rewrite (ArithmeticTypedSourceSuperReplayData.prop_ext' _ _ _ _ _ _ _ E);reflexivity. Qed.
Lemma entry_ext V w p q Z x (E:forall j,p j=q j):entry V w p Z x=entry V w q Z x.
Proof. unfold entry;f_equal;apply point_ext;intro j;unfold act;rewrite E;reflexivity. Qed.
Lemma entry_rename V w p Z x f:rename_formula f (entry V w p Z x)=entry (rename_term f V) (rename_term f w) (act f p) (rename_term f Z) (rename_term f x).
Proof. unfold entry;rewrite all_block_rename,point_rename,!up_rename;f_equal;apply point_ext;intro j;unfold act;apply up_rename. Qed.
Lemma entry_subst V w p Z x f:subst_formula f (entry V w p Z x)=entry (subst_term f V) (subst_term f w) (sub f p) (subst_term f Z) (subst_term f x).
Proof. unfold entry;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;f_equal;apply point_ext;intro j;unfold act;apply lifted_up. Qed.
Lemma property_inst V w p Z x:inst x (property V w p Z)=entry V w p Z x.
Proof. unfold property,inst;rewrite entry_subst,!instantiate_shift_term;apply entry_ext;intro j;unfold act;apply instantiate_shift_term. Qed.
Lemma property_rename V w p Z f:rename_formula (lift_rename f) (property V w p Z)=property (rename_term f V) (rename_term f w) (act f p) (rename_term f Z).
Proof. unfold property;rewrite entry_rename,!rename_shift;apply entry_ext;intro j;unfold act;apply rename_shift. Qed.
Lemma candidate_rename V w p Z Q f:rename_formula f (candidate V w p Z Q)=candidate (rename_term f V) (rename_term f w) (act f p) (rename_term f Z) (rename_term f Q).
Proof. unfold candidate;rewrite realizes_rename,property_rename;reflexivity. Qed.
Lemma entry_bounded V w p Z x:bounded (entry V w p Z x).
Proof. apply alls_bounded,bounded_imp;[constructor|apply ArithmeticTypedSourceSuperReplayData.prop_bounded]. Qed.
Lemma prop_inst w p Z n t v u:inst u (prop (shift_term w) (act Datatypes.S p) (shift_term Z) n t v)=
 prop w p Z (subst_term (replace_zero u) n) (subst_term (replace_zero u) t) (subst_term (replace_zero u) v).
Proof. unfold inst;rewrite ArithmeticTypedSourceSuperReplayData.prop_subst,!instantiate_shift_term;apply ArithmeticTypedSourceSuperReplayData.prop_ext';intro j;unfold act;apply instantiate_shift_term. Qed.
Definition change G w p Z n t v m a z (N:derives G (Eq n m)) (T:derives G (Eq t a)) (V:derives G (Eq v z)) (H:derives G (prop w p Z n t v)):derives G (prop w p Z m a z).
Proof.
 pose proof (eq_subst G n m (prop (shift_term w) (act Datatypes.S p) (shift_term Z) (Var 0) (shift_term t) (shift_term v))) as A;rewrite !prop_inst,!instantiate_shift_term in A.
 pose proof (eq_subst G t a (prop (shift_term w) (act Datatypes.S p) (shift_term Z) (shift_term m) (Var 0) (shift_term v))) as B;rewrite !prop_inst,!instantiate_shift_term in B.
 pose proof (eq_subst G v z (prop (shift_term w) (act Datatypes.S p) (shift_term Z) (shift_term m) (shift_term a) (Var 0))) as C;rewrite !prop_inst,!instantiate_shift_term in C.
 exact (C V (B T (A N H))).
Defined.
Definition intro_entry G V w p Z n t u (H:derives G (prop w p Z n t u)):derives G (entry V w p Z (query n t u)).
Proof.
 pose proof (push 3 V G _ H) as P;unfold raise in P;rewrite ArithmeticTypedSourceSuperReplayData.prop_rename in P.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?F::?K) _=>pose proof (here K F) as en end;unfold up,query in en;rewrite invoke_rename in en.
 eapply change;[exact (argument _ _ _ _ _ 0 en)|exact (argument _ _ _ _ _ 1 en)|exact (argument _ _ _ _ _ 2 en)|apply under;exact P].
Defined.
Definition use_entry G V w p Z Q n t u (H:derives G (entry V w p Z (query n t u))) (F:derives G (reach V Q n t u)):derives G (prop w p Z n t u).
Proof.
 pose (a:=fun i=>match i with 0=>u|1=>t|_=>n end).
 assert (B:forall i,i<3->derives G (Le (a i) V)).
 {intros [|[|[|i]]] Hi;try lia;apply reflects;first [exact (field_bound G Q (Succ V) Context [n;t;u] 2 F)|exact (field_bound G Q (Succ V) Context [n;t;u] 1 F)|exact (field_bound G Q (Succ V) Context [n;t;u] 0 F)]. }
 pose proof (assigned 3 G V _ a B H) as P;rewrite point_subst,!assign_up in P;erewrite (point_ext _ _ p) in P;[eapply imp_elim;[exact P|apply eq_reflexivity]|intro j;unfold act;apply assign_up].
Defined.
Definition child G V w p Z Q n t u (R:derives G (candidate V w p Z Q)) (F:derives G (reach V Q n t u)):derives G (prop w p Z n t u).
Proof. eapply use_entry;[|exact F].
 pose proof (ArithmeticRememberedInvariant.extract G _ Q (Succ V) (query n t u) R (and_left _ _ _ F) (and_right _ _ _ F)) as P;rewrite property_inst in P;exact P. Defined.
Definition result G V w p Z Q n t u (I:derives G (ArithmeticFiniteRelationInduction.invariant (property V w p Z) Q (Succ V))) (F:derives G (reach V Q n t u)):derives G (prop w p Z n t u).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ _ (query n t u) I (and_left _ _ _ F)) as A.
 change (derives G (Imp (inst (query n t u) (ArithmeticMembershipInterpretation.membership Q)) (inst (query n t u) (property V w p Z)))) in A.
 rewrite ArithmeticMembershipInterpretation.membership_inst,property_inst in A.
 exact (use_entry G V w p Z Q n t u (imp_elim _ _ _ A (and_right _ _ _ F)) F).
Defined.
End ArithmeticTypedSourceSuperReplayInvariant.
Print Assumptions ArithmeticTypedSourceSuperReplayInvariant.result.
