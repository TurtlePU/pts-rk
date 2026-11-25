(** The induction assertion for finite contextual reduction. Any entry whose
    starting term is normal in the supplied checker fixes that term. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticCallSyntax
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticOrderDeductions
 ArithmeticDiscreteOrder ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticUniversalBlocks ArithmeticCallBounds ArithmeticCallArguments ArithmeticFiniteComprehension ArithmeticFiniteSets
 ArithmeticFiniteSetActions ArithmeticRememberedInvariant ArithmeticArgumentPruning ArithmeticFactTransport
 ArithmeticWorkerBodyParallelProgram ArithmeticMembershipInterpretation ArithmeticFiniteRelationInduction ArithmeticPrefixRules.
Module ArithmeticNormalReductionInvariant.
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
Definition normal T d n t:=Or (ArithmeticNormalizedFacts.fact T d ArithmeticNormalizedProgram.Normal [n;t])
 (ArithmeticNormalizedFacts.fact T d ArithmeticNormalizedProgram.AtomicNormal [n;t]).
Definition point T d x n t u:=Imp (Eq x (query n t u)) (Imp (normal T d n t) (Eq t u)).
Definition entry V T d x:=alls 3 V (point (up 3 T) (up 3 d) (up 3 x) (Var 2) (Var 1) (Var 0)).
Definition property V T d:=entry (shift_term V) (shift_term T) (shift_term d) (Var 0).
Definition candidate V T d Q:=realizes (property V T d) Q (Succ V).
Lemma normal_rename T d n t f:rename_formula f (normal T d n t)=normal (rename_term f T) (rename_term f d) (rename_term f n) (rename_term f t).
Proof. unfold normal;cbn [rename_formula];rewrite !ArithmeticNormalizedFacts.fact_rename;reflexivity. Qed.
Lemma point_rename T d x n t u f:rename_formula f (point T d x n t u)=point (rename_term f T) (rename_term f d) (rename_term f x) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold point,query;cbn [rename_formula];rewrite invoke_rename,normal_rename;reflexivity. Qed.
Lemma entry_rename V T d x f:rename_formula f (entry V T d x)=entry (rename_term f V) (rename_term f T) (rename_term f d) (rename_term f x).
Proof. unfold entry;rewrite all_block_rename,point_rename,!up_rename;reflexivity. Qed.
Lemma point_subst T d x n t u f:subst_formula f (point T d x n t u)=point (subst_term f T) (subst_term f d) (subst_term f x) (subst_term f n) (subst_term f t) (subst_term f u).
Proof. unfold point,query,normal,ArithmeticNormalizedFacts.fact;cbn [subst_formula];rewrite invoke_subst,!fact_subst;reflexivity. Qed.
Lemma entry_subst V T d x f:subst_formula f (entry V T d x)=entry (subst_term f V) (subst_term f T) (subst_term f d) (subst_term f x).
Proof. unfold entry;rewrite ArithmeticUniversalBlocks.block_subst,point_subst,!lifted_up;reflexivity. Qed.
Lemma property_inst V T d x:inst x (property V T d)=entry V T d x.
Proof. unfold inst,property;rewrite entry_subst,!instantiate_shift_term;reflexivity. Qed.
Lemma property_rename V T d f:rename_formula (lift_rename f) (property V T d)=property (rename_term f V) (rename_term f T) (rename_term f d).
Proof. unfold property;rewrite entry_rename,!rename_shift;reflexivity. Qed.
Lemma candidate_rename V T d Q f:rename_formula f (candidate V T d Q)=candidate (rename_term f V) (rename_term f T) (rename_term f d) (rename_term f Q).
Proof. unfold candidate;rewrite realizes_rename,property_rename;reflexivity. Qed.
Lemma entry_bounded V T d x:bounded (entry V T d x).
Proof. apply alls_bounded,bounded_imp;[constructor|apply bounded_imp;[apply bounded_or;apply fact_bounded|constructor]]. Qed.
Definition move G T d n k t a (K:derives G (Eq n k)) (A:derives G (Eq t a)) (F:derives G (normal T d n t)):derives G (normal T d k a).
Proof. eapply or_elim;[exact F|apply or_left|apply or_right];eapply ArithmeticFactTransport.transport;[|apply here| |apply here];split;[apply under;exact K|split;[apply under;exact A|exact tt]|apply under;exact K|split;[apply under;exact A|exact tt]]. Defined.
Definition intro_entry G V T d n t u (H:derives G (Imp (normal T d n t) (Eq t u))):derives G (entry V T d (query n t u)).
Proof.
 pose proof (push 3 V G _ H) as P;unfold raise in P;cbn [rename_formula] in P;rewrite normal_rename in P.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro.
 match goal with |-derives (?A::?E::?K) _=>pose proof (under (E::K) A E (here K E)) as en end.
 unfold up,query in en;rewrite invoke_rename in en.
 pose proof (argument _ _ _ _ _ 0 en) as e0;pose proof (argument _ _ _ _ _ 1 en) as e1;pose proof (argument _ _ _ _ _ 2 en) as e2.
 eapply transitivity;[apply symmetry;exact e1|eapply transitivity;[|exact e2]].
 eapply imp_elim;[relax P|eapply move;[apply symmetry;exact e0|apply symmetry;exact e1|apply here]].
Defined.
Definition use_entry G V T d Q n t u (H:derives G (entry V T d (query n t u))) (F:derives G (reach V Q n t u)):
 derives G (Imp (normal T d n t) (Eq t u)).
Proof.
 pose (a:=fun i=>match i with 0=>u|1=>t|_=>n end).
 assert (B:forall i,i<3->derives G (Le (a i) V)).
 {intros [|[|[|i]]] Hi;try lia;apply reflects;first [exact (field_bound G Q (Succ V) Context [n;t;u] 2 F)|exact (field_bound G Q (Succ V) Context [n;t;u] 1 F)|exact (field_bound G Q (Succ V) Context [n;t;u] 0 F)]. }
 pose proof (assigned 3 G V _ a B H) as P;rewrite point_subst,!assign_up in P;eapply imp_elim;[exact P|apply eq_reflexivity].
Defined.
Definition child G V T d Q n t u (R:derives G (candidate V T d Q)) (F:derives G (reach V Q n t u)):
 derives G (Imp (normal T d n t) (Eq t u)).
Proof. eapply use_entry;[|exact F].
 pose proof (ArithmeticRememberedInvariant.extract G _ Q (Succ V) (query n t u) R (and_left _ _ _ F) (and_right _ _ _ F)) as P;rewrite property_inst in P;exact P. Defined.
Definition result G V T d Q n t u (I:derives G (ArithmeticFiniteRelationInduction.invariant (property V T d) Q (Succ V))) (F:derives G (reach V Q n t u)):
 derives G (Imp (normal T d n t) (Eq t u)).
Proof.
 pose proof (ArithmeticPrefixRules.use_row G _ _ (query n t u) I (and_left _ _ _ F)) as A.
 change (derives G (Imp (inst (query n t u) (ArithmeticMembershipInterpretation.membership Q)) (inst (query n t u) (property V T d)))) in A.
 rewrite ArithmeticMembershipInterpretation.membership_inst,property_inst in A.
 exact (use_entry G V T d Q n t u (imp_elim _ _ _ A (and_right _ _ _ F)) F).
Defined.
End ArithmeticNormalReductionInvariant.
Print Assumptions ArithmeticNormalReductionInvariant.child.
