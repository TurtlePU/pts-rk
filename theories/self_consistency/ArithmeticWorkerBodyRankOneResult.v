(** A single rank-one reset can contain arbitrarily many applications and
    generated beta heads. Its complete output has a bound fixed by the two
    input codes and the open context length. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticDigitSubstitution
 ArithmeticAdditionOrder ArithmeticAdditionCancellation ArithmeticExponentLaws ArithmeticMultiplicationLaws ArithmeticCallBounds
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticRelativeHornCases
 ArithmeticRelativeHornSyntax ArithmeticFactTransport ArithmeticRawExponentBudget ArithmeticNumericEnvelopes ArithmeticPairEnvelope ArithmeticCallEnvelope
 ArithmeticCallSyntax ArithmeticRawReplacementProgram ArithmeticEnvironmentInvariantProgram ArithmeticEnvironmentNodesProgram ArithmeticShiftNodesSyntax ArithmeticBoundedTermNodes ArithmeticEnvironmentNodesSetup ArithmeticTermNodesSyntax ArithmeticTermNodesBounds ArithmeticTermNodesProgram ArithmeticTermNodesTotality
 ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodyRankOneSyntax ArithmeticWorkerBodyRankOneCounts ArithmeticWorkerBodyRankOne ArithmeticWorkerBodyIdentityCounts
 ArithmeticWorkerBodySortWorkerSyntax ArithmeticWorkerBodySortSetup ArithmeticWorkerBodySortSupport ArithmeticWorkerBodySortCodeSyntax ArithmeticWorkerBodySortCode
 ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortPreservation ArithmeticWorkerBodyZeroProjection ArithmeticTreeCodes ArithmeticTermTowerBounds ArithmeticDigitBounds.
Module ArithmeticWorkerBodyRankOneResult.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticEnvironmentNodesSetup.ArithmeticEnvironmentNodesSetup
 ArithmeticWorkerBodyRankOneCounts.ArithmeticWorkerBodyRankOneCounts.
Definition mass w:=ArithmeticWorkerBodyRankOneWeight.weight (Succ w) (Succ w).
Definition ceiling w:=Add (Succ w) (mass w).
Definition code w:=Exp (ArithmeticRawExponentBudget.exponent (ceiling w) Zero (mass w)).
Lemma mass_rename w f : rename_term f (mass w)=mass (rename_term f w). Proof. reflexivity. Qed.
Lemma ceiling_rename w f : rename_term f (ceiling w)=ceiling (rename_term f w). Proof. reflexivity. Qed.
Lemma code_rename w f : rename_term f (code w)=code (rename_term f w).
Proof. unfold code;cbn [rename_term];rewrite ArithmeticRawExponentBudget.exponent_rename;reflexivity. Qed.
Lemma code_subst w f : subst_term f (code w)=code (subst_term f w).
Proof. unfold code;cbn [subst_term];rewrite ArithmeticRawExponentBudget.exponent_subst;reflexivity. Qed.
Definition image_mass G w : derives G (Le (Succ w) (mass w)).
Proof.
 eapply transitive with (t:=ArithmeticWorkerBodyRankOneWeight.weight (Succ w) (Succ Zero));[|apply ArithmeticWorkerBodyRankOneWeight.monotone,ArithmeticRawExponentBudget.successor_positive].
 eapply transitive;[|apply ArithmeticCallBounds.forget_successor,ArithmeticExponentLaws.lower].
 eapply right_equality;[apply symmetry,ArithmeticMultiplicationLaws.one_right|apply successor_right,successor_right,reflexive].
Defined.
Definition input_count G S R C H n t w (M:derives G (ArithmeticCheckerFacts.model S R (Succ S)))
 (N:derives G (ArithmeticTermNodesProgram.model C H)) (size:derives G (Le (ArithmeticTermNodesBounds.limit S) C))
 (sc:derives G (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;t])) (B:derives G (Le t w)) :
 derives G (ArithmeticBoundedTermNodes.entry C H w t).
Proof.
 pose proof (renaming _ _ Datatypes.S B) as PB;cbn [rename_formula] in PB.
 eapply ex_elim;[exact (ArithmeticTermNodesTotality.total _ _ _ _ _ _ _ M N size sc)|].
 unfold shift_formula;rewrite ArithmeticBoundedTermNodes.entry_rename.
 eapply ArithmeticBoundedTermNodes.introduce;[eapply transitive;[eapply and_left;apply here|relax PB]|eapply and_right;eapply and_right;apply here].
Defined.
Definition substituted G P H w n t u v (M:derives G (conditions P)) (MW:derives G (ArithmeticWorkerBodyIdentityCounts.worker P H))
 (max:derives G (Le (mass w) (entry_bound P))) (small:derives G (Le t w))
 (U:derives G (count P (Succ w) u)) (F:derives G (ArithmeticHereditaryFacts.fact H (Succ (raw_bound P)) SubstituteForm [Succ Zero;Zero;n;t;u;v])) :
 derives G (count P (mass w) v).
Proof.
 pose proof (narrow _ _ _ M (ArithmeticRawExponentBudget.successor_positive G w) (transitive _ _ _ _ (image_mass G w) max)) as narrow.
 eapply (ArithmeticHereditaryFacts.cases _ SubstituteForm (raw_bound P) (syntax_table P) (Succ (syntax_bound P)) H (Succ (raw_bound P))
 [Succ Zero;Zero;n;t;u;v]);[|exact MW|exact F]. split;[|exact tt].
 pose proof (push 7 (raw_bound P) G _ M) as PM;unfold raise in PM;rewrite conditions_rename in PM.
 pose proof (push 7 (raw_bound P) G _ narrow) as PN;unfold raise in PN;rewrite conditions_rename in PN.
 pose proof (push 7 (raw_bound P) G _ MW) as PW;unfold raise in PW;rewrite ArithmeticWorkerBodyIdentityCounts.worker_rename in PW.
 pose proof (push 7 (raw_bound P) G _ small) as PT;unfold raise in PT;cbn [rename_formula] in PT.
 pose proof (push 7 (raw_bound P) G _ max) as PK;unfold raise in PK;cbn [rename_formula] in PK;rewrite mass_rename in PK.
 pose proof (push 7 (raw_bound P) G _ U) as PU;unfold raise in PU;rewrite count_rename in PU.
 unfold ArithmeticRelativeHornCases.branch,raise;rewrite count_rename,mass_rename.
 let args:=constr:([Var 0;Var 1;Var 2;Var 3;Var 4;Var 5]) in
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Succ Zero;Zero;n;t;u;v] 0 ER;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Succ Zero;Zero;n;t;u;v] 1 EZ;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Succ Zero;Zero;n;t;u;v] 3 ET;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Succ Zero;Zero;n;t;u;v] 4 EU;
 ArithmeticWorkerBodyZeroProjection.argument_at substitute_form SubstituteForm args [Succ Zero;Zero;n;t;u;v] 5 EV.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 0 Push [Var 1;Var 2;Var 4;Var 6] hp.
 ArithmeticWorkerBodyZeroProjection.recursive_at substitute_form 1 Replace [Var 0;Add (Var 1) (Var 2);Var 6;Var 3;Var 5] hr.
 match goal with |-derives ?J _=>assert (BOUND:derives J (Le (ArithmeticWorkerBodyRankOneWeight.weight (Succ (up 7 w)) (Var 3)) (mass (up 7 w)))) by
 (apply ArithmeticWorkerBodyRankOneWeight.monotone,successor_right;eapply left_equality;[apply symmetry;exact ET|relax PT]) end.
 eapply ArithmeticBoundedTermNodes.transport;[exact EV|]. eapply ArithmeticBoundedTermNodes.enlarge;[exact BOUND|].
 eapply (ArithmeticWorkerBodyRankOne.bound _ (up_parameters 7 P) (up 7 H) _ (Add (Var 1) (Var 2)) (Var 6));
 [relax PM|relax PW|apply ArithmeticRawExponentBudget.successor_positive|eapply transitive;[apply image_mass|relax PK]| |
 eapply transitive;[exact BOUND|relax PK]|].
 - eapply (ArithmeticWorkerBodyIdentityCounts.bounded_push _ (at_budget (up_parameters 7 P) (Succ (up 7 w))) (up 7 H) (Var 2) (Var 4));
   [relax PN|relax PW|eapply ArithmeticBoundedTermNodes.transport;[apply symmetry;exact EU|relax PU]|].
   eapply ArithmeticFactTransport.transport;[|exact hp]. split;[exact EZ|repeat (split;[apply eq_reflexivity|]);exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact hr]. split;[exact ER|repeat (split;[apply eq_reflexivity|]);exact tt].
Defined.
Definition price G S R C H V T w n v
 (M:derives G (ArithmeticWorkerBodySortCodeSyntax.model S R C H V T))
 (sc:derives G (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;v]))
 (support:derives G (ArithmeticWorkerBodySortSupport.fact V T (ceiling w) v))
 (counted:derives G (ArithmeticBoundedTermNodes.entry C H (mass w) v)) (nW:derives G (Le n w)) :
 derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as PM;rewrite ArithmeticWorkerBodySortCodeSyntax.model_rename in PM.
 pose proof (renaming _ _ Datatypes.S sc) as PS;rewrite ArithmeticCheckerFacts.fact_rename in PS;cbn [map rename_term] in PS.
 pose proof (renaming _ _ Datatypes.S support) as PU;rewrite ArithmeticWorkerBodySortSupport.fact_rename,ceiling_rename in PU.
 pose proof (renaming _ _ Datatypes.S nW) as PN;cbn [rename_formula] in PN.
 eapply ex_elim;[exact counted|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 match goal with |-derives (?Z::?J) _=>pose proof (and_left _ _ _ (here J Z)) as size;
 pose proof (and_right _ _ _ (here J Z)) as nodes end.
 eapply transitive with (t:=Add (shift_term v) (ArithmeticTreeCodes.numeral 16));[apply ArithmeticAdditionCancellation.extend_right|].
 match goal with |-derives ?J _=>change (derives J (ArithmeticRawExponentBudget.result (ceiling (shift_term w)) Zero (mass (shift_term w)) (shift_term v))) end.
 eapply ArithmeticCallEnvelope.enlarge;[apply ArithmeticRawExponentBudget.monotone;exact size|].
 eapply ArithmeticWorkerBodySortCode.bound;[relax PM|relax PS|exact nodes|relax PU|].
 apply ArithmeticAdditionOrder.monotone;[apply successor_right;relax PN|exact size].
Defined.
Definition data S R W H w n t u v:=And (ArithmeticCheckerFacts.model S R (Succ S))
 (And (ArithmeticHereditaryFacts.model W R (Succ S) H (Succ W))
 (And (ArithmeticCheckerFacts.fact R (Succ S) Scope [Succ n;t])
 (And (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;u])
 (And (ArithmeticCheckerFacts.fact R (Succ S) Scope [n;v])
 (And (Le n w) (And (Le t w) (And (Le u w)
 (ArithmeticHereditaryFacts.fact H (Succ W) SubstituteForm [Succ Zero;Zero;n;t;u;v])))))))).
Lemma data_rename S R W H w n t u v f : rename_formula f (data S R W H w n t u v)=data (rename_term f S) (rename_term f R) (rename_term f W) (rename_term f H)
 (rename_term f w) (rename_term f n) (rename_term f t) (rename_term f u) (rename_term f v).
Proof. unfold data;cbn [rename_formula];rewrite ArithmeticCheckerFacts.model_rename,ArithmeticHereditaryFacts.model_rename,!ArithmeticCheckerFacts.fact_rename,ArithmeticHereditaryFacts.fact_rename;reflexivity. Qed.
Definition nodes S W w:=Add (ArithmeticTermNodesBounds.limit S)
 (ArithmeticTermNodesProgram.query (Add S W) (mass w)).
Definition count_lists W w:=ArithmeticEnvironmentNodesProgram.query (mass w) W.
Definition supports W w:=ArithmeticWorkerBodySortSupport.query (ceiling w) (Add W (ceiling w)).
Lemma nodes_rename S W w f : rename_term f (nodes S W w)=nodes (rename_term f S) (rename_term f W) (rename_term f w).
Proof. unfold nodes;cbn [rename_term];rewrite ArithmeticTermNodesBounds.limit_rename;unfold ArithmeticTermNodesProgram.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma lists_rename W w f : rename_term f (count_lists W w)=count_lists (rename_term f W) (rename_term f w).
Proof. unfold count_lists;rewrite ArithmeticEnvironmentNodesProgram.query_rename;reflexivity. Qed.
Lemma supports_rename W w f : rename_term f (supports W w)=supports (rename_term f W) (rename_term f w).
Proof. unfold supports,ArithmeticWorkerBodySortSupport.query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Ltac select_from p := first [exact p|let v:=constr:(and_left _ _ _ p) in exact v|let v:=constr:(and_right _ _ _ p) in select_from v].
Definition from_models G S R W H w n t u v D N A T F
 (start:derives G (data S R W H w n t u v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports W w) T))
 (entries:derives G (ArithmeticEnvironmentInvariantProgram.model Context (supports W w) T (Succ (supports W w)) F (Succ (supports W w)))) :
 derives G (Le v (code w)).
Proof.
 pose (P:=EnvironmentNodeParameters S R W D (nodes S W w) N (count_lists W w) A (mass w)).
 pose (Q:=ArithmeticWorkerBodySortSetup.SupportParameters S R W (supports W w) T (supports W w) F (ceiling w)).
 assert (CM:derives G (conditions P)).
 { apply and_intro;[select_from start|apply and_intro;[exact raw|apply and_intro;[exact node|apply and_intro;[exact list|]]]].
   apply and_intro;[apply reflexive|apply and_intro;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticWorkerBodyRankOneWeight.positive]]. }
 assert (sortroom:derives G (Le (ArithmeticWorkerBodySortSupport.query (ceiling w) W) (supports W w))).
 { apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (SM:derives G (ArithmeticWorkerBodySortSetup.conditions Q)).
 { apply and_intro;[select_from start|apply and_intro;[exact sup|apply and_intro;[exact entries|apply and_intro;exact sortroom]]]. }
 assert (seedroom:derives G (Le (ArithmeticWorkerBodySortSupport.query (ceiling w) (ceiling w)) (supports W w))).
 { apply ArithmeticShiftNodesSyntax.query_monotone;[apply reflexive|apply ArithmeticDigitBounds.extend_left]. }
 assert (small:derives G (Le w (ceiling w))) by (eapply transitive;[apply successor_right,reflexive|apply ArithmeticAdditionCancellation.extend_right]).
 eapply (price G S R (nodes S W w) N (supports W w) T);[apply and_intro;[select_from start|apply and_intro;assumption]|select_from start| | |select_from start].
 - eapply (ArithmeticWorkerBodySortPreservation.single _ Q H (Succ Zero) n t u);[exact SM|select_from start|select_from start| |];
   (eapply (ArithmeticWorkerBodySortSeed.seed _ S R);[select_from start|exact sup|exact seedroom|eapply transitive;[select_from start|exact small]|select_from start]).
 - eapply (substituted _ P H w n t u);[exact CM|select_from start|apply reflexive|select_from start| |select_from start].
   eapply input_count;[select_from start|exact node|apply ArithmeticAdditionCancellation.extend_right| |apply successor_right;select_from start].
   exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ start)))).
Defined.
Definition with_support G S R W H w n t u v D N A T
 (start:derives G (data S R W H w n t u v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 (sup:derives G (ArithmeticWorkerBodySortSupport.model (supports W w) T))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite data_rename in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 pose proof (renaming _ _ Datatypes.S sup) as Psup;rewrite ArithmeticWorkerBodySortSupport.model_rename,supports_rename in Psup.
 eapply ex_elim;[exact (ArithmeticEnvironmentInvariantProgram.exists_model G Context (supports W w) T (Succ (supports W w)) (Succ (supports W w)))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (from_models _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (shift_term D) (shift_term N) (shift_term A) (shift_term T) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|relax Psup|eapply and_right;apply here].
Defined.
Definition with_count_lists G S R W H w n t u v D N A
 (start:derives G (data S R W H w n t u v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 (list:derives G (ArithmeticEnvironmentNodesProgram.model (count_lists W w) (nodes S W w) N A))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite data_rename in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 pose proof (renaming _ _ Datatypes.S list) as Plist;rewrite ArithmeticEnvironmentNodesProgram.model_rename,lists_rename,nodes_rename in Plist.
 eapply ex_elim;[exact (ArithmeticWorkerBodySortSupport.exists_model G (supports W w))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_support _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (shift_term D) (shift_term N) (shift_term A) (Var 0));[relax PS|relax Praw|relax Pnode|relax Plist|eapply and_right;apply here].
Defined.
Definition with_nodes G S R W H w n t u v D N
 (start:derives G (data S R W H w n t u v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 (node:derives G (ArithmeticTermNodesProgram.model (nodes S W w) N))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite data_rename in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 pose proof (renaming _ _ Datatypes.S node) as Pnode;rewrite ArithmeticTermNodesProgram.model_rename,nodes_rename in Pnode.
 eapply ex_elim;[exact (ArithmeticEnvironmentNodesProgram.exists_model G (count_lists W w) (nodes S W w) N)|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_count_lists _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (shift_term D) (shift_term N) (Var 0));[relax PS|relax Praw|relax Pnode|eapply and_right;apply here].
Defined.
Definition with_raw G S R W H w n t u v D
 (start:derives G (data S R W H w n t u v))
 (raw:derives G (ArithmeticRawReplacementProgram.model W R (Succ S) D (Succ W)))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite data_rename in PS.
 pose proof (renaming _ _ Datatypes.S raw) as Praw;rewrite ArithmeticRawReplacementProgram.model_rename in Praw.
 eapply ex_elim;[exact (ArithmeticTermNodesProgram.exists_model G (nodes S W w))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_nodes _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (shift_term D) (Var 0));[relax PS|relax Praw|eapply and_right;apply here].
Defined.
Definition bound G S R W H w n t u v 
 (start:derives G (data S R W H w n t u v))
 : derives G (Le v (code w)).
Proof.
 pose proof (renaming _ _ Datatypes.S start) as PS;rewrite data_rename in PS.
 eapply ex_elim;[exact (ArithmeticRawReplacementProgram.exists_model G W R (Succ S) (Succ W))|];unfold shift_formula;cbn [rename_formula];rewrite code_rename.
 eapply (with_raw _ (shift_term S) (shift_term R) (shift_term W) (shift_term H) (shift_term w) (shift_term n) (shift_term t) (shift_term u) (shift_term v) (Var 0));[relax PS|eapply and_right;apply here].
Defined.
Definition height:=ArithmeticTermTowerBounds.height (code (Var 0)).
Definition tower_bound G w : derives G (Le (code w) (ArithmeticTermTowerBounds.iterate height w)).
Proof. pose proof (ArithmeticTermTowerBounds.expression_bound (code (Var 0)) G (fun _=>w) w (fun _=>reflexive G w)) as X.
 rewrite code_subst in X;exact X. Defined.
End ArithmeticWorkerBodyRankOneResult.
Print Assumptions ArithmeticWorkerBodyRankOneResult.bound.
Print Assumptions ArithmeticWorkerBodyRankOneResult.tower_bound.
