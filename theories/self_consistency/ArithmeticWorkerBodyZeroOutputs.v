(** At the bottom rank, both fields of a completed beta have the elementary
    bound for original single substitution. The observing worker table
    may be arbitrarily large. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticDomainDeductions
 ArithmeticFormulaActions ArithmeticDigitSubstitution ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticFactTransport ArithmeticRelativeHornCases ArithmeticAdditionOrder ArithmeticTypedEnvironmentSyntax
 ArithmeticRawReplacementProgram ArithmeticPushEnvironmentViews ArithmeticRawSingleSubstitution
 ArithmeticWorkerBodyZeroSyntax ArithmeticWorkerBodyZeroProjection ArithmeticSubstitutionModelRecovery
 ArithmeticOriginalModelExistence ArithmeticRawSubstitutionModelSyntax ArithmeticTermTowerBounds ArithmeticHereditaryNormalSetup
 ArithmeticSubstitutionNodes ArithmeticSubstitutionNodesSyntax ArithmeticTermNodesProgram ArithmeticFusedWorkerStep ArithmeticWorkerBodyReserve ArithmeticTowerSyntax ArithmeticBoundedDigits.
Module ArithmeticWorkerBodyZeroOutputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticDigitSubstitution.ArithmeticDigitSubstitution ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds
 ArithmeticSubstitutionModelRecovery.ArithmeticSubstitutionModelRecovery ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticWorkerBodyZeroProjection.ArithmeticWorkerBodyZeroProjection.

Definition models S R W H:=And (model S R (Succ S)) (ArithmeticHereditaryFacts.model W R (Succ S) H (Succ W)).
Definition data S R D n t u:=And (Le (size D) S) (And (fact R (Succ S) Scope [Succ n;t])
 (And (fact R (Succ S) Scope [n;u]) (And (Le n D) (And (Le t D) (Le u D))))).
Lemma models_rename S R W H f : rename_formula f (models S R W H)=models (rename_term f S) (rename_term f R) (rename_term f W) (rename_term f H).
Proof. unfold models;cbn [rename_formula];rewrite model_rename,ArithmeticHereditaryFacts.model_rename;reflexivity. Qed.
Lemma data_rename S R D n t u f : rename_formula f (data S R D n t u)=data (rename_term f S) (rename_term f R) (rename_term f D) (rename_term f n) (rename_term f t) (rename_term f u).
Proof. unfold data;cbn [rename_formula];rewrite size_rename,!fact_rename;reflexivity. Qed.

Definition original G S R D n t u v (MR:derives G (model S R (Succ S))) (BD:derives G (data S R D n t u))
 (F:derives G (fact R (Succ S) Substitute [Zero;u;t;v])) : derives G (Le v (size D)).
Proof.
 pose proof (renaming _ _ Datatypes.S MR) as PM;rewrite model_rename in PM.
 pose proof (renaming _ _ Datatypes.S BD) as PB;rewrite data_rename in PB.
 pose proof (renaming _ _ Datatypes.S F) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 pose proof (ArithmeticOriginalModelExistence.exists_model G (size D) (Succ (size D))) as EX.
 unfold shift_term in EX;cbn [rename_term] in EX;rewrite size_rename in EX.
 eapply ex_elim;[exact EX|];unfold shift_formula;cbn [rename_formula];rewrite size_rename.
 eapply reflects;eapply (field_bound _ (Var 0) _ Substitute [Zero;shift_term u;shift_term t;shift_term v] 3).
 eapply (recover _ _ _ (size (shift_term D)) (Var 0) (shift_term D) (shift_term n));
 [relax PM|eapply and_right;apply here|apply reflexive|apply ArithmeticOrderDeductions.zero|
 eapply and_left;eapply and_right;relax PB|eapply and_left;do 2 eapply and_right;relax PB|relax PF|
 eapply and_left;do 3 eapply and_right;relax PB|eapply and_left;do 4 eapply and_right;relax PB|do 5 eapply and_right;relax PB].
Defined.

Definition identity_fact G S R W H D n I t u v (M:derives G (models S R W H)) (B:derives G (data S R D n t u))
 (ID:derives G (ArithmeticHereditaryFacts.fact H (Succ W) Identity [n;I]))
 (F:derives G (ArithmeticWorkerBodyZeroSyntax.hered W H n (binary GExtend I u) t v)) : derives G (fact R (Succ S) Substitute [Zero;u;t;v]).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite models_rename in PM.
 pose proof (renaming _ _ Datatypes.S B) as PB;rewrite data_rename in PB.
 pose proof (renaming _ _ Datatypes.S ID) as PI;rewrite ArithmeticHereditaryFacts.fact_rename in PI;cbn [map rename_term] in PI.
 pose proof (renaming _ _ Datatypes.S F) as PF;unfold ArithmeticWorkerBodyZeroSyntax.hered in PF;rewrite ArithmeticHereditaryFacts.fact_rename in PF;
 cbn [map rename_term] in PF;rewrite ArithmeticBinaryConstructors.binary_rename in PF.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G W R (Succ S) (Succ W))|].
 unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 eapply (ArithmeticRawSingleSubstitution.single _ (shift_term S) (shift_term R) (shift_term W) (Var 0) (shift_term H) (shift_term D)
  (shift_term n) (shift_term I) (shift_term u) (shift_term t) (shift_term v));
 [eapply and_left;relax PM|eapply and_right;apply here|eapply and_right;relax PM|relax PI|eapply and_left;relax PB|
 eapply and_left;eapply and_right;relax PB|eapply and_left;do 2 eapply and_right;relax PB| |
 eapply and_left;do 3 eapply and_right;relax PB|eapply and_left;do 4 eapply and_right;relax PB|do 5 eapply and_right;relax PB].
 eapply project;[eapply and_right;relax PM|eapply and_right;apply here|relax PF].
Defined.

Definition pushed_fact G S R W H D n E t u v (M:derives G (models S R W H)) (B:derives G (data S R D n t u))
 (P:derives G (ArithmeticHereditaryFacts.fact H (Succ W) Push [Zero;n;u;E]))
 (F:derives G (ArithmeticWorkerBodyZeroSyntax.hered W H n E t v)) : derives G (fact R (Succ S) Substitute [Zero;u;t;v]).
Proof.
 pose proof (push 1 W G _ M) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 1 W G _ B) as PB;unfold raise in PB;rewrite data_rename in PB.
 pose proof (push 1 W G _ F) as PF;unfold raise,ArithmeticWorkerBodyZeroSyntax.hered in PF;rewrite ArithmeticHereditaryFacts.fact_rename in PF;cbn [map rename_term] in PF.
 eapply (ArithmeticBoundedQuantifierBlocks.eliminate 1 W);[|exact (ArithmeticPushEnvironmentViews.base_view _ W R (Succ S) H n u E (and_right _ _ _ M) P)].
 unfold raise;rewrite fact_rename;cbn [map rename_term].
 eapply (identity_fact _ (up 1 S) (up 1 R) (up 1 W) (up 1 H) (up 1 D) (up 1 n) (Var 0) (up 1 t) (up 1 u));
 [relax PM|relax PB|eapply and_right;apply here|].
 eapply ArithmeticFactTransport.transport;[|relax PF].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[eapply and_left;apply here|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]]].
Defined.

Definition original_fact G S R W H D n t u v (M:derives G (models S R W H)) (B:derives G (data S R D n t u))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ W) SubstituteForm [Zero;Zero;n;t;u;v])) : derives G (fact R (Succ S) Substitute [Zero;u;t;v]).
Proof.
 eapply (ArithmeticHereditaryFacts.cases _ SubstituteForm W R (Succ S) H (Succ W) [Zero;Zero;n;t;u;v]);[|eapply and_right;exact M|exact F].
 split;[|exact tt].
 pose proof (push 7 W G _ M) as PM;unfold raise in PM;rewrite models_rename in PM.
 pose proof (push 7 W G _ B) as PB;unfold raise in PB;rewrite data_rename in PB.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite fact_rename;cbn [map rename_term].
 let args:=constr:([Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) in
 argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 0 ER;
 argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 1 EZ;
 argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 2 EN;
 argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 3 ET;
 argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 4 EU;
 argument_at substitute_form SubstituteForm args [Zero;Zero;n;t;u;v] 5 EV.
 recursive_at substitute_form 0 Push [Var 1;Var 2;Var 4;Var 6] hp.
 recursive_at substitute_form 1 Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] hr.
 eapply (pushed_fact _ (up 7 S) (up 7 R) (up 7 W) (up 7 H) (up 7 D) (up 7 n) (Var 6) (up 7 t) (up 7 u));[relax PM|relax PB| |].
 - eapply ArithmeticFactTransport.transport;[|exact hp]. split;[exact EZ|split;[exact EN|split;[exact EU|split;[apply eq_reflexivity|exact tt]]]].
 - eapply ArithmeticFactTransport.transport;[|exact hr]. split;[exact ER|split;[|split;[apply eq_reflexivity|split;[exact ET|split;[exact EV|exact tt]]]]].
   eapply transitivity;[apply addition;[exact EZ|exact EN]|apply ArithmeticAdditionOrder.left_zero].
Defined.

Definition single G S R W H D n t u v (M:derives G (models S R W H)) (B:derives G (data S R D n t u))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ W) SubstituteForm [Zero;Zero;n;t;u;v])) : derives G (Le v (size D)).
Proof. exact (original G S R D n t u v (and_left _ _ _ M) B (original_fact _ _ _ _ _ _ _ _ _ _ M B F)). Defined.

Lemma scope_height : height (syntax_limit (Var 0))=70.
Proof. vm_compute;reflexivity. Qed.
Lemma target_height : height (ArithmeticRawSubstitutionModelSyntax.target (Var 0))=94.
Proof. vm_compute;reflexivity. Qed.
Definition size_bound G w : derives G (Le (size w) (iterate 164 w)).
Proof.
 pose proof (expression_bound (syntax_limit (Var 0)) G (fun _=>w) w (fun _=>reflexive G w)) as HS;
 rewrite syntax_limit_subst,scope_height in HS.
 pose (x:=syntax_limit w).
 pose proof (expression_bound (ArithmeticRawSubstitutionModelSyntax.target (Var 0)) G (fun _=>x) x (fun _=>reflexive G x)) as HT;
 rewrite ArithmeticRawSubstitutionModelSyntax.target_subst,target_height in HT.
 eapply transitive;[exact HT|].
 change (derives G (Le (iterate 94 x) (iterate (94+70) w)));rewrite iterate_add;apply monotone;exact HS.
Defined.
Definition pair_at_jump G S R W H h M b T grade i w J n t C u v V
 (seg:derives G (ArithmeticTowerSyntax.segment h M b T)) (space:derives G (Le (ArithmeticWorkerBodyReserve.jump grade i) h))
 (entry:derives G (ArithmeticBoundedDigits.digitF T b i w)) (next:derives G (ArithmeticBoundedDigits.digitF T b (ArithmeticWorkerBodyReserve.jump grade i) J))
 (model:derives G (models S R W H)) (tdata:derives G (data S R w n t u)) (cdata:derives G (data S R w n C u))
 (subject:derives G (ArithmeticHereditaryFacts.fact H (Succ W) SubstituteForm [Zero;Zero;n;t;u;v]))
 (classifier:derives G (ArithmeticHereditaryFacts.fact H (Succ W) SubstituteForm [Zero;Zero;n;C;u;V])) :
 derives G (And (Le v J) (Le V J)).
Proof.
 assert (price:derives G (Le (size w) J)).
 { eapply (ArithmeticWorkerBodyReserve.grow _ h M b T grade i w);[exact seg|exact space|exact entry|exact next|].
   eapply transitive;[apply size_bound|apply height_monotone;lia]. }
 apply and_intro;[eapply transitive;[eapply single;[exact model|exact tdata|exact subject]|exact price]|
 eapply transitive;[eapply single;[exact model|exact cdata|exact classifier]|exact price]].
Defined.
Definition count G S R W H D n t u v V Q st su (M:derives G (models S R W H)) (B:derives G (data S R D n t u))
 (F:derives G (ArithmeticHereditaryFacts.fact H (Succ W) SubstituteForm [Zero;Zero;n;t;u;v]))
 (counter:derives G (ArithmeticTermNodesProgram.model V Q)) (capacity:derives G (ArithmeticSubstitutionNodesSyntax.capacity S V (Mul st su)))
 (body:derives G (ArithmeticTermNodesProgram.fact V Q t st)) (arg:derives G (ArithmeticTermNodesProgram.fact V Q u su)) :
 derives G (ArithmeticSubstitutionNodesSyntax.result V Q st su v).
Proof. exact (ArithmeticSubstitutionNodes.bound G S R V Q t Zero u v st su (and_left _ _ _ M) counter capacity body arg
 (original_fact _ _ _ _ _ _ _ _ _ _ M B F)). Defined.
End ArithmeticWorkerBodyZeroOutputs.
Print Assumptions ArithmeticWorkerBodyZeroOutputs.single.
Print Assumptions ArithmeticWorkerBodyZeroOutputs.size_bound.
Print Assumptions ArithmeticWorkerBodyZeroOutputs.pair_at_jump.
Print Assumptions ArithmeticWorkerBodyZeroOutputs.count.
