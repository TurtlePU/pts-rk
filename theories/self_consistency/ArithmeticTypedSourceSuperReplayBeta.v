(** Replay the exact original computed-head substitution using local scope,
   substitution and size tables. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticCheckerFacts ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallBounds ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticParallelPassInduction ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassNodes ArithmeticParallelPassBeta ArithmeticParallelPassBudget ArithmeticSuperdevelopment ArithmeticWorkerBodyParallelProgram
 ArithmeticWorkerBodyRankOneResult ArithmeticWorkerBodyRankOneWeight ArithmeticWorkerBodySortSupport ArithmeticDigitBounds ArithmeticAdditionCancellation ArithmeticBoundedTermNodes
 ArithmeticDigitSubstitution ArithmeticDiscreteOrder ArithmeticScopeConstructors ArithmeticScopeViews ArithmeticScopeCarrier ArithmeticModelCarrier
 ArithmeticParallelBetaCounts ArithmeticParallelSortSubstitution ArithmeticWorkerBodySortViews ArithmeticWorkerBodyRankOneCounts ArithmeticExistingRawSubstitution ArithmeticSubstitutionScope
 ArithmeticTypedSourceSuperReplayData ArithmeticOriginalModelExistence ArithmeticSubstitutionFunctionality ArithmeticArgumentPruning ArithmeticHornProofs ArithmeticFiniteSetActions.
Module ArithmeticTypedSourceSuperReplayBeta.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticParallelPassBounds.ArithmeticParallelPassBounds ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticParallelPassData.ArithmeticParallelPassData
 ArithmeticTypedSourceSuperReplayData.ArithmeticTypedSourceSuperReplayData ArithmeticParallelPassNodes.ArithmeticParallelPassNodes.
Local Abbreviation sb R B u t v:=(fact R (Succ B) Substitute [Zero;u;t;v]).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let K:=constr:(and_right _ _ _ H) in get K].
Definition same G C R W S u t v z (M:derives G (model C R (Succ C))) (N:derives G (model W S (Succ W))) (A:derives G (sb R C u t v)) (B:derives G (sb S W u t z)):derives G (Eq v z).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as mm;rewrite model_rename in mm.
 pose proof (renaming _ _ Datatypes.S N) as nn;rewrite model_rename in nn.
 pose proof (renaming _ _ Datatypes.S A) as aa;rewrite fact_rename in aa;cbn [map rename_term] in aa.
 pose proof (renaming _ _ Datatypes.S B) as bb;rewrite fact_rename in bb;cbn [map rename_term] in bb.
 eapply ex_elim;[exact (ArithmeticOriginalModelExistence.exists_model G (Add C W) (Succ (Add C W)))|];unfold shift_formula;cbn [rename_formula].
 eapply (ArithmeticSubstitutionFunctionality.substitution_unique _ (shift_term (Add C W)) (Var 0) Zero (shift_term u) (shift_term t));[eapply and_right;apply here| |].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term C));[apply ArithmeticAdditionCancellation.extend_right|apply under;exact mm|eapply and_right;apply here|apply under;exact aa].
 - eapply (ArithmeticModelCarrier.original_fact _ (shift_term W));[apply ArithmeticDigitBounds.extend_left|apply under;exact nn|eapply and_right;apply here|apply under;exact bb].
Defined.
Definition restrict_raw G C R W S u t v (M:derives G (model C R (Succ C))) (N:derives G (model W S (Succ W)))
 (A:derives G (sb R C u t v)) (L:derives G (ArithmeticExistingRawSubstitution.result W S Zero u t)):derives G (sb S W u t v).
Proof.
 pose proof (renaming _ _ Datatypes.S M) as mm;rewrite model_rename in mm.
 pose proof (renaming _ _ Datatypes.S N) as nn;rewrite model_rename in nn.
 pose proof (renaming _ _ Datatypes.S A) as aa;rewrite fact_rename in aa;cbn [map rename_term] in aa.
 eapply ex_elim;[exact L|];unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives (?F::?K) _=>pose proof (and_right _ _ _ (here K F)) as sub end.
 eapply ArithmeticFactTransport.transport;[|exact sub];split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[|exact tt]]]].
 eapply same;[apply under;exact nn|apply under;exact mm|exact sub|apply under;exact aa].
Defined.
Definition beta G w p Z C R n f u a t U v (P:derives G (local w p Z)) (M:derives G (model C R (Succ C))) (I:derives G (input w p n (binary TApp f u)))
 (L:derives G (value w p Z n f (binary TLam a t))) (A:derives G (value w p Z n u U)) (D:derives G (sb R C U t v)):
 derives G (value w p Z n (binary TApp f u) v).
Proof.
 pose proof (and_left _ _ _ P) as MP;pose proof (and_left _ _ _ I) as B.
 assert (N:derives G (Le n w)) by (eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact B]).
 assert (T:derives G (Le (binary TApp f u) w)) by (eapply transitive;[apply ArithmeticDigitBounds.extend_left|exact B]).
 assert (body0:derives G (fact (p 0) (Succ (small w)) Scope [Succ n;t])).
 { eapply ArithmeticParallelPassBeta.compact;[exact MP|apply scope_input;exact N|eapply transitive;[apply ArithmeticCallBounds.forget_successor,second_bound|get L]|].
   eapply and_right;eapply (ArithmeticScopeViews.node_children _ LamNode);[get MP|get L]. }
 assert (argument:derives G (fact (p 0) (Succ (small w)) Scope [n;U])) by
 (eapply ArithmeticParallelPassBeta.compact;[exact MP|apply ArithmeticCallBounds.forget_successor,scope_input;exact N|get A|get A]).
 assert (R1:derives G (sb (p 1) (raw w) U t v)).
 { eapply restrict_raw;[exact M|get MP|exact D|].
   eapply (ArithmeticExistingRawSubstitution.construct G (small w) (p 0));[get MP|get MP|apply ArithmeticDigitBounds.extend_left|exact argument|exact body0|apply ArithmeticOrderDeductions.zero]. }
 assert (VR:derives G (Le v (region w))) by (eapply transitive;[apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ _ _ 3 R1)|apply raw_region]).
 pose proof (ArithmeticWorkerBodyRankOneWeight.product G (Succ w) TApp f u) as mult.
 eapply finish;[exact MP|exact N|exact T| | | |].
 - eapply ArithmeticSuperdevelopment.beta;[get P|get L|get A|exact R1|apply run_room;[apply n_room;exact N|apply n_room;exact T|exact VR]].
 - eapply (ArithmeticSubstitutionScope.scope_substitute _ (raw w) (scopes w) (p 1) (p 2) n Zero U t v);[apply ArithmeticScopeCarrier.field_limit;apply raw_region|get MP|get MP|apply ArithmeticOrderDeductions.zero| |get A|exact R1].
   eapply (ArithmeticModelCarrier.original_fact _ (small w) (raw w) (p 0) (p 1));[apply ArithmeticAdditionCancellation.extend_right|get MP|get MP|exact body0].
 - eapply (ArithmeticParallelSortSubstitution.preserve _ (raw w) (p 1));[get MP|get MP|apply sort_room,raw_region| |get A|exact R1].
   eapply and_right;eapply (ArithmeticWorkerBodySortViews.children _ LamNode);[get MP|get L].
 - eapply ArithmeticBoundedTermNodes.enlarge;[exact mult|].
   eapply (ArithmeticParallelBetaCounts.substitute _ (raw w) (p 1) (nodes w) (p 5) U t v (weight w f) (weight w u) (ArithmeticWorkerBodyRankOneResult.mass w));
   [get MP|get MP|apply node_room;[apply raw_region|apply reflexive]|exact R1|eapply transitive;[exact mult|apply weight_mass;exact T]| |get A].
   eapply ArithmeticWorkerBodyRankOneCounts.body_count;[get MP|get L].
Qed.
End ArithmeticTypedSourceSuperReplayBeta.
Print Assumptions ArithmeticTypedSourceSuperReplayBeta.beta.
