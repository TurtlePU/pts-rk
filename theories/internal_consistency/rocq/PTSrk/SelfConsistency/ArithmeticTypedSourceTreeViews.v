(** Inversion of the actual binary checker head and its accepted proof tree. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticInductionSyntax ArithmeticPrefixRules
  ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes ArithmeticNaturalModelRecovery ArithmeticScopeCarrier.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticStrongInduction ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticSuccessorDeductions ArithmeticPairDeductions ArithmeticCallSyntax ArithmeticCallBounds ArithmeticCallCongruence ArithmeticHornProofs ArithmeticHornCases ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticScopeConstructors ArithmeticScopeClauseViews ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.
From PTSrk.SelfConsistency Require Import StructuralCodes ArithmeticHornModelSubstitution ArithmeticFiniteSetActions ArithmeticFormulaScopes ArithmeticFiniteComprehension ArithmeticTreeDeductions ArithmeticCheckerRules ArithmeticCallCongruence ArithmeticFiniteLeastRelation ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticClauseAssignments ArithmeticWitnessAssignments ArithmeticTraceFiniteModel ArithmeticTraceInputBounds ArithmeticCheckerArithmetization ArithmeticOriginalModelExistence ArithmeticProfileConstruction ArithmeticTerminalWorkerProfile ArithmeticPartialWorkerProfile.
Module ArithmeticTypedSourceTreeViews.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticInductionSyntax.ArithmeticInductionSyntax
  ArithmeticPrefixRules.ArithmeticPrefixRules ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseRenaming.ArithmeticClauseRenaming
  ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax.ArithmeticBoundedClauseSyntax
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticLocalAssignments.ArithmeticLocalAssignments
  ArithmeticUniversalBlocks.ArithmeticUniversalBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticNumericEnvelopes.ArithmeticNumericEnvelopes.

Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticStrongInduction.ArithmeticStrongInduction ArithmeticDigitBounds.ArithmeticDigitBounds ArithmeticAdditionCancellation.ArithmeticAdditionCancellation ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCallBounds.ArithmeticCallBounds ArithmeticCallCongruence.ArithmeticCallCongruence ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticScopeConstructors.ArithmeticScopeConstructors ArithmeticScopeClauseViews.ArithmeticScopeClauseViews ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.

Import StructuralCodes ArithmeticClauseArguments.ArithmeticClauseArguments ArithmeticTreeCodes.ArithmeticTreeCodes.
Definition bottom_type:=binary TPi (unary TSort (nc 0)) (unary TVar (nc 0)).
Definition bottom_claim t:=tj (nc 0) (atom GEmpty) t bottom_type.
Lemma tj_rename d C t A rho : rename_term rho (tj d C t A)=
 tj (rename_term rho d) (rename_term rho C) (rename_term rho t) (rename_term rho A).
Proof. unfold tj;rewrite ArithmeticArgumentPruning.unary_rename,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma claim_rename t rho : rename_term rho (bottom_claim t)=bottom_claim (rename_term rho t).
Proof. unfold bottom_claim;rewrite tj_rename;reflexivity. Qed.
Definition root_point V R p c t l:=And (fact R (Succ V) Binary [c;p;l]) (fact R (Succ V) Tree [c;bottom_claim t]).
Definition root V R p:=ArithmeticBoundedQuantifierBlocks.exists_block 3 V (root_point (up 3 V) (up 3 R) (up 3 p) (Var 2) (Var 1) (Var 0)).
Lemma root_point_rename V R p c t l f : rename_formula f (root_point V R p c t l)=
 root_point (rename_term f V) (rename_term f R) (rename_term f p) (rename_term f c) (rename_term f t) (rename_term f l).
Proof. unfold root_point;cbn [rename_formula];rewrite !fact_rename;cbn [map rename_term];rewrite claim_rename;reflexivity. Qed.
Lemma root_point_subst V R p c t l f : subst_formula f (root_point V R p c t l)=
 root_point (subst_term f V) (subst_term f R) (subst_term f p) (subst_term f c) (subst_term f t) (subst_term f l).
Proof. unfold root_point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma root_rename V R p f : rename_formula f (root V R p)=root (rename_term f V) (rename_term f R) (rename_term f p).
Proof. unfold root;rewrite block_rename,root_point_rename,!up_rename;reflexivity. Qed.
Definition source G V R p (MR:derives G (model V R (Succ V))) (F:derives G (fact R (Succ V) BottomQuery [p])) : derives G (root V R p).
Proof.
 eapply ArithmeticHornCases.checker;[|exact MR|eapply and_left;exact F|eapply and_right;exact F].
 split;[|exact tt]. unfold branch;change (local_count bottom_query) with 4;unfold raise;rewrite root_rename.
 match goal with |-derives ?C _=>
 pose proof (argument C bottom_query R (Succ V) BottomQuery [Var 0] [p] 0 eq_refl (here _ _)) as E;
 pose proof (premise C bottom_query R (Succ V) (invoke BottomQuery [p]) 0 Binary [Var 1;Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HB;
 pose proof (premise C bottom_query R (Succ V) (invoke BottomQuery [p]) 1 Tree [Var 1;bottom_claim (Var 2)] ltac:(cbn;lia) eq_refl (here _ _)) as HT end.
 change (local_count bottom_query) with 4 in E,HB,HT.
 eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>Var 3|1=>Var 2|_=>Var 1 end)).
 - intros [|[|[|i]]] H;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - rewrite root_point_subst,!ArithmeticLocalAssignments.assign_up;apply and_intro;[|exact HT].
   eapply ArithmeticFactTransport.transport;[|exact HB];split;[apply eq_reflexivity|split;[exact E|split;[apply eq_reflexivity|exact tt]]].
Defined.

Theorem from_trace G R (MR:derives G (model (Var 0) R (Succ (Var 0))))
 (H:derives G (embed ArithmeticCheckerArithmetization.A)) : derives G (root (Var 0) R (Var 1)).
Proof.
 eapply source;[exact MR|apply and_intro].
 - pose proof (ArithmeticTraceInputBounds.predicate_query_bound G ArithmeticCheckerRules.program (invoke BottomQuery [Var 0]) H) as B.
   unfold shift_term in B;rewrite invoke_rename in B;apply successor_monotone;exact B.
 - eapply ArithmeticTraceFiniteModel.checker_member;[eapply ArithmeticFiniteLeastRelation.least_closed;exact MR|exact H].
Qed.
Definition node_point V R c j r cs qs := And (Eq (pair_term j (pair_term r cs)) c)
 (And (fact R (Succ V) Rule [r;j;qs]) (fact R (Succ V) Children [cs;qs])).
Definition node V R c j := ArithmeticBoundedQuantifierBlocks.exists_block 3 V
 (node_point (up 3 V) (up 3 R) (up 3 c) (up 3 j) (Var 2) (Var 1) (Var 0)).
Lemma node_point_rename V R c j r cs qs f : rename_formula f (node_point V R c j r cs qs)=
 node_point (rename_term f V) (rename_term f R) (rename_term f c) (rename_term f j) (rename_term f r) (rename_term f cs) (rename_term f qs).
Proof. unfold node_point;cbn [rename_formula];rewrite !pair_rename,!fact_rename;reflexivity. Qed.
Lemma node_point_subst V R c j r cs qs f : subst_formula f (node_point V R c j r cs qs)=
 node_point (subst_term f V) (subst_term f R) (subst_term f c) (subst_term f j) (subst_term f r) (subst_term f cs) (subst_term f qs).
Proof. unfold node_point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma node_rename V R c j f : rename_formula f (node V R c j)=node (rename_term f V) (rename_term f R) (rename_term f c) (rename_term f j).
Proof. unfold node;rewrite block_rename,node_point_rename,!up_rename;reflexivity. Qed.
Definition unpack_node G V R c j (MR:derives G (model V R (Succ V))) (D:derives G (fact R (Succ V) Tree [c;j])) : derives G (node V R c j).
Proof.
 eapply ArithmeticHornCases.checker;[|exact MR|eapply and_left;exact D|eapply and_right;exact D].
 split;[|exact tt]. unfold branch;change (local_count tree_node) with 4;unfold raise;rewrite node_rename.
 pose (args:=[pair_term (Var 0) (pair_term (Var 1) (Var 2));Var 0]).
 match goal with |-derives ?C _=>
 pose proof (argument C tree_node R (Succ V) Tree args [c;j] 0 eq_refl (here _ _)) as EC;
 pose proof (argument C tree_node R (Succ V) Tree args [c;j] 1 eq_refl (here _ _)) as EJ;
 pose proof (premise C tree_node R (Succ V) (invoke Tree [c;j]) 0 Rule [Var 1;Var 0;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HR;
 pose proof (premise C tree_node R (Succ V) (invoke Tree [c;j]) 1 Children [Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC end.
 change (local_count tree_node) with 4 in EC,EJ,HR,HC.
 eapply (ArithmeticWitnessAssignments.witnesses _ 3 _ _ (fun i=>match i with 0=>Var 3|1=>Var 2|_=>Var 1 end)).
 - intros [|[|[|i]]] H;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
 - rewrite node_point_subst,!ArithmeticLocalAssignments.assign_up. apply and_intro.
   + eapply ArithmeticEquality.transitivity;[|exact EC]. apply ArithmeticCallCongruence.pair_equal;[apply symmetry;exact EJ|apply eq_reflexivity].
   + apply and_intro;[|exact HC]. eapply ArithmeticFactTransport.transport;[|exact HR].
     split;[apply eq_reflexivity|split;[exact EJ|split;[apply eq_reflexivity|exact tt]]].
Defined.
Definition head_point V R cs j js p rest:=And (Eq (pair_term p rest) cs)
 (And (fact R (Succ V) Tree [p;j]) (fact R (Succ V) Children [rest;js])).
Definition head_view V R cs j js:=ArithmeticBoundedQuantifierBlocks.exists_block 2 V
 (head_point (up 2 V) (up 2 R) (up 2 cs) (up 2 j) (up 2 js) (Var 1) (Var 0)).
Lemma head_point_rename V R cs j js p rest f : rename_formula f (head_point V R cs j js p rest)=
 head_point (rename_term f V) (rename_term f R) (rename_term f cs) (rename_term f j) (rename_term f js) (rename_term f p) (rename_term f rest).
Proof. unfold head_point;cbn [rename_formula];rewrite pair_rename,!fact_rename;reflexivity. Qed.
Lemma head_point_subst V R cs j js p rest f : subst_formula f (head_point V R cs j js p rest)=
 head_point (subst_term f V) (subst_term f R) (subst_term f cs) (subst_term f j) (subst_term f js) (subst_term f p) (subst_term f rest).
Proof. unfold head_point;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma head_view_rename V R cs j js f : rename_formula f (head_view V R cs j js)=head_view (rename_term f V) (rename_term f R) (rename_term f cs) (rename_term f j) (rename_term f js).
Proof. unfold head_view;rewrite block_rename,head_point_rename,!up_rename;reflexivity. Qed.
Definition unpack_head G V R cs j js (MR:derives G (model V R (Succ V)))
 (D:derives G (fact R (Succ V) Children [cs;pair_term j js])) : derives G (head_view V R cs j js).
Proof.
 eapply ArithmeticHornCases.checker;[|exact MR|eapply and_left;exact D|eapply and_right;exact D].
 split.
 - unfold branch;apply false_elim.
   match goal with |-derives ?C _=>pose proof (argument C children_nil R (Succ V) Children [atom GEmpty;atom GEmpty] [cs;pair_term j js] 1 eq_refl (here _ _)) as E end.
   change (local_count children_nil) with 0 in E;cbn [nth] in E;unfold up in E;rewrite pair_rename in E.
   eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number GEmpty));[cbn;lia|apply symmetry;exact E].
 - split;[|exact tt]. unfold branch;change (local_count children_cons) with 4;unfold raise;rewrite head_view_rename.
   pose (args:=[pair_term (Var 0) (Var 1);pair_term (Var 2) (Var 3)]).
   match goal with |-derives ?C _=>
   pose proof (argument C children_cons R (Succ V) Children args [cs;pair_term j js] 0 eq_refl (here _ _)) as EC;
   pose proof (argument C children_cons R (Succ V) Children args [cs;pair_term j js] 1 eq_refl (here _ _)) as EJ;
   pose proof (premise C children_cons R (Succ V) (invoke Children [cs;pair_term j js]) 0 Tree [Var 0;Var 2] ltac:(cbn;lia) eq_refl (here _ _)) as HT;
   pose proof (premise C children_cons R (Succ V) (invoke Children [cs;pair_term j js]) 1 Children [Var 1;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as HC end.
   change (local_count children_cons) with 4 in EC,EJ,HT,HC;cbn [nth args] in EJ;unfold up in EJ;rewrite pair_rename in EJ.
   eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun i=>match i with 0=>Var 1|_=>Var 0 end)).
   + intros [|[|i]] B;try lia;apply under;apply ArithmeticClauseAssignments.variable_bound;lia.
   + rewrite head_point_subst,!ArithmeticLocalAssignments.assign_up;apply and_intro;[exact EC|].
     apply and_intro;[eapply two_equal;[apply eq_reflexivity|eapply ArithmeticPairDeductions.first;exact EJ|exact HT]|
     eapply two_equal;[apply eq_reflexivity|eapply ArithmeticPairDeductions.second;exact EJ|exact HC]].
Defined.
Lemma scoped_terms t : forall n f g, term_bound t<=n -> (forall i,i<n->f i=g i)->rename_term f t=rename_term g t.
Proof.
 induction t as [i| |t IH|x IHx y IHy|x IHx y IHy|t IH];intros k f g H E;cbn [term_bound rename_term] in *.
 - rewrite E by lia;reflexivity.
 - reflexivity.
 - rewrite (IH k f g H E);reflexivity.
 - rewrite (IHx k f g ltac:(lia) E),(IHy k f g ltac:(lia) E);reflexivity.
 - rewrite (IHx k f g ltac:(lia) E),(IHy k f g ltac:(lia) E);reflexivity.
 - rewrite (IH k f g H E);reflexivity.
Qed.
Lemma scoped_formulas A : forall n f g, ArithmeticFormulaScopes.formula_scope n A ->
 (forall i,i<n->f i=g i)->rename_formula f A=rename_formula g A.
Proof.
 induction A as [x y|x y| |A IHA B IHB|A IHA B IHB|A IHA B IHB|A IHA|A IHA];intros k f g H E;cbn [ArithmeticFormulaScopes.formula_scope rename_formula] in *.
 1,2: destruct H as [X Y];rewrite (scoped_terms x k f g X E),(scoped_terms y k f g Y E);reflexivity.
 1: reflexivity.
 all: try (destruct H as [X Y];rewrite (IHA k f g X E),(IHB k f g Y E);reflexivity).
 all: f_equal;apply (IHA (S k));[exact H|intros [|i] Hi;cbn [lift_rename];[reflexivity|rewrite E by lia;reflexivity]].
Qed.
Definition with_model V p:=BEx (ArithmeticFiniteSetActions.capacity (Succ V))
 (And (model (shift_term V) (Var 0) (Succ (shift_term V))) (root (shift_term V) (Var 0) (shift_term p))).
Lemma with_model_rename V p f : rename_formula f (with_model V p)=with_model (rename_term f V) (rename_term f p).
Proof. unfold with_model,BEx;cbn [rename_formula];rewrite model_rename,root_rename;cbn [rename_term];rewrite !rename_shift;reflexivity. Qed.
Theorem binary_root G (H:derives G (embed ArithmeticCheckerArithmetization.A)) :
 derives G (with_model (Var 0) (Var 1)).
Proof.
 assert (Z:derives [] (Imp (model (Var 0) (Var 2) (Succ (Var 0)))
  (Imp (embed ArithmeticCheckerArithmetization.A) (root (Var 0) (Var 2) (Var 1))))).
 { apply imp_intro,imp_intro;eapply from_trace;[apply under,here|apply here]. }
 pose (rho:=fun i=>match i with 0=>1|1=>2|_=>0 end).
 pose proof (renaming _ _ rho Z) as P;cbn [rename_formula] in P;rewrite model_rename,root_rename in P.
 assert (K:rename_formula rho (embed ArithmeticCheckerArithmetization.A)=shift_formula (embed ArithmeticCheckerArithmetization.A)).
 { apply (scoped_formulas _ 2);[apply ArithmeticFormulaScopes.predicate_embed_scope,ArithmeticCheckerArithmetization.A_scope|
 intros [|[|i]] Hi;try lia;reflexivity]. }
 rewrite K in P.
 eapply ex_elim;[apply (ArithmeticOriginalModelExistence.exists_model G (Var 0) (Succ (Var 0)))|].
 unfold shift_formula;rewrite with_model_rename;unfold with_model;apply (ex_intro _ _ (Var 0));unfold inst;cbn [subst_formula];
 rewrite ArithmeticHornModelSubstitution.original_model_subst;unfold root at 1;rewrite ArithmeticGroundHornSyntax.block_subst,root_point_subst;
 rewrite !lifted_up;cbn [subst_term replace_zero];apply and_intro;[eapply and_left;apply here|].
 apply and_intro;[eapply and_right;apply here|]. eapply imp_elim;[eapply imp_elim;[eapply ArithmeticOrderDeductions.closed;exact P|eapply and_right;apply here]|].
 apply under;exact (renaming _ _ S H).
Qed.
Definition sentence:=All (All (Imp (embed ArithmeticCheckerArithmetization.A) (with_model (Var 0) (Var 1)))).
Theorem universal : derives [] sentence.
Proof. do 2 apply all_intro;apply imp_intro,binary_root,here. Qed.
End ArithmeticTypedSourceTreeViews.
Print Assumptions ArithmeticTypedSourceTreeViews.from_trace.
Print Assumptions ArithmeticTypedSourceTreeViews.unpack_node.
Print Assumptions ArithmeticTypedSourceTreeViews.unpack_head.
Print Assumptions ArithmeticTypedSourceTreeViews.universal.
