(** A fixed original substitution machine and two joint equation tables.
    The budget b bounds all substituted syntax. The envelope at top pays
    for written equations independently of their contextual depth. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax
  ArithmeticRawSubstitutionCarrier ArithmeticSubstitutionScope ArithmeticTermTowerBounds ArithmeticModelCarrier
  ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticFormulaActions ArithmeticFactTransport.
From AgreementIntegration Require AgreementApplicationBudget.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetShiftCoherenceSetup ArithmeticOffsetShiftProgram
  ArithmeticCallSyntax ArithmeticOffsetShiftEnvelopes ArithmeticInterchangeCarrier ArithmeticScopeCarrier ArithmeticSerializationBounds ArithmeticRawSubstitutionBounds.
From ManuscriptPassSignedCut Require Import PaidStep EndpointScopes.
From ManuscriptPassSignedWalk Require OffsetOperand.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptProbeDepth Require ScopeNodes.
From ManuscriptPassRounds Require RoundLogic.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticRawSubstitutionSetup.ArithmeticRawSubstitutionSetup ArithmeticRawSubstitutionSyntax.ArithmeticRawSubstitutionSyntax.
Local Abbreviation rn:=rename_term. Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation env:=RoundLogic.env.
Definition params (e:env) := RawSubstitutionParameters (e 10) (e 11) (e 12) (e 13) (e 14) (e 15) (e 16)
  (e 17) (e 18) (e 19) (e 20) (e 21) (e 22).
Definition origin (e:env) i := nth i [e 1;e 2;e 3;e 4;e 10;e 11] Zero.
Definition services (e:env) := And (conditions (params e)) (And (EndpointScopes.resources (origin e))
  (And (model (e 5) (e 6) (Succ (e 5))) (And (TypingProgram.model (e 7) (e 6) (Succ (e 5)) (e 8))
  (And (Le (it 153 (e 19)) (e 5)) (And (Le (Workspace.price (e 19)) (e 0))
  (And (Le (Workspace.price (cap (e 0) (e 9))) (e 7)) (And (Le (e 1) (e 9)) (Le (e 1) (e 0))))))))).
Local Abbreviation act f e:=(RoundLogic.mapped (rn f) e).
Local Lemma machine_sub P f : subst_formula f (conditions P)=conditions (subst_parameters f P).
Proof.
 unfold conditions,ArithmeticOffsetShiftCoherenceSetup.conditions,ArithmeticInterchangeCarrier.limit;cbn [subst_formula].
 rewrite !ArithmeticHornModelSubstitution.original_model_subst,ArithmeticOffsetShiftProgram.model_subst,
 ArithmeticCallSyntax.invoke_subst,ArithmeticOffsetShiftEnvelopes.limit_subst,ArithmeticScopeCarrier.scope_limit_subst,
 ArithmeticSerializationBounds.limit_subst,ArithmeticRawSubstitutionBounds.limit_subst,fact_subst;reflexivity.
Qed.
Lemma services_sub e : subst_formula e (services Var) = services e.
Proof.
 unfold services;cbn [subst_formula];rewrite machine_sub.
 assert (proj:subst_formula e (EndpointScopes.resources (origin Var))=EndpointScopes.resources (origin e)).
 { unfold EndpointScopes.resources,ScopeNodes.frame,TypingProgram.model,model;cbn [subst_formula];
   rewrite !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,
   !ArithmeticHornModelSubstitution.original_operator_subst,!ArithmeticScopeCarrier.ArithmeticScopeCarrier.scope_limit_subst;reflexivity. }
 rewrite proj,ArithmeticHornModelSubstitution.original_model_subst;unfold TypingProgram.model,Workspace.price;
 rewrite ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst,
 !ArithmeticTermTowerBounds.iterate_subst,AgreementApplicationBudget.capacity_sub;reflexivity.
Qed.
Lemma services_ren e f : rename_formula f (services e) = services (act f e).
Proof. rewrite <-(services_sub e),ArithmeticFormulaActions.rename_subst_formula,services_sub;reflexivity. Qed.
Local Abbreviation row W R:= (fact R (Succ W)).
Definition input (e:env) (signed:bool) n key s t :=
  row (e 1) (e 2) (if signed then Tree else Context) [Succ n;key;s;t].
Definition answer (e:env) (signed:bool) n key x y :=
  ticket (if signed then Tree else Context) (e 7) (e 8) (e 0) key n x y.
Definition live e n k d u := And (Le k n) (OffsetOperand.state (params e) n d u).
Definition substitutions e k u s t x y := And (output (params e) k u s x) (output (params e) k u t y).
Lemma answer_ren e signed n key x y f:rename_formula f (answer e signed n key x y)=
  answer (act f e) signed (rn f n) (rn f key) (rn f x) (rn f y).
Proof. unfold answer;rewrite ticket_ren;reflexivity. Qed.
Lemma live_ren e n k d u f:rename_formula f (live e n k d u)=live (act f e) (rn f n) (rn f k) (rn f d) (rn f u).
Proof. unfold live;cbn [rename_formula];rewrite OffsetOperand.state_ren;reflexivity. Qed.
Lemma subs_ren e k u s t x y f:rename_formula f (substitutions e k u s t x y)=
  substitutions (act f e) (rn f k) (rn f u) (rn f s) (rn f t) (rn f x) (rn f y).
Proof. unfold substitutions;cbn [rename_formula];rewrite !output_rename;reflexivity. Qed.
Local Ltac get h:=first [exact h|exact (and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h) in get r].
Definition original_scopes G e signed n key s t (m:derives G (services e)) (v:derives G (input e signed n key s t)) :
 derives G (EndpointScopes.scopes (origin e) (Succ n) s t).
Proof. apply (EndpointScopes.endpoints G (origin e) signed (Succ n) key s t);[unfold services in m;get m|destruct signed;exact v]. Qed.
Lemma bound G e (m:derives G (services e)) : derives G (Le (e 19) (e 0)).
Proof. eapply transitive;[apply (ArithmeticTermTowerBounds.increasing 256)|unfold services,Workspace.price in m;get m]. Qed.
Theorem output_scope G e n k d u s x (m:derives G (services e)) (l:derives G (live e n k d u))
 (s0:derives G (source (params e) n s)) (cut:derives G (output (params e) k u s x)) :
 derives G (row (e 5) (e 6) Scope [n;x]).
Proof.
 pose (machine:=and_left _ _ _ m).
 pose (orig:=ArithmeticRawSubstitutionCarrier.original_fact G (params e) Scope _ machine s0).
 pose (op:=ArithmeticModelCarrier.original_fact G _ _ _ _ Scope _ (ArithmeticRawSubstitutionCarrier.scope_to_target _ _ machine)
   (scope_model _ _ machine) (target_model _ _ machine) (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ l)))).
 assert (dst:derives G (model (e 5) (e 6) (Succ(e 5)))) by (unfold services in m;get m).
 assert (cost:derives G (Le (ArithmeticScopeCarrier.ArithmeticScopeCarrier.scope_limit (e 19)) (e 5))).
 { pose proof (ArithmeticTermTowerBounds.expression_bound (ArithmeticScopeCarrier.ArithmeticScopeCarrier.scope_limit (Var 0))
     G (fun _=>e 19) (e 19) (fun _=>reflexive _ _)) as v;rewrite ArithmeticScopeCarrier.ArithmeticScopeCarrier.scope_limit_subst in v.
   eapply transitive;[exact v|]. eapply transitive;[apply (ArithmeticTermTowerBounds.height_monotone _ 153);vm_compute;lia|
     unfold services in m;get m]. }
 exact (ArithmeticSubstitutionScope.scope_substitute G (e 19) (e 5) (e 20) (e 6) n k u s x cost
   (target_model _ _ machine) dst (and_left _ _ _ l) orig
   (ArithmeticScopeCarrier.ArithmeticScopeCarrier.lift_fact _ _ _ _ _ _ _ cost (target_model _ _ machine) dst op) cut).
Qed.
Print Assumptions output_scope.
