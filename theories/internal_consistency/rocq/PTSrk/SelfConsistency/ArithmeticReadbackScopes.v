(** Original input and output Scope for WeakTarget, ReadN and ReadA,
    proved jointly in EA by complete induction on the original certificate. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
  ArithmeticOrderDeductions ArithmeticPairDeductions ArithmeticInductionSyntax ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticModelCarrier
  ArithmeticRelativeHornActions ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticNormalizedProgram ArithmeticNormalizedFacts
  ArithmeticScopeConstructors ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax ArithmeticReadbackScopeBounds.
From PTSrk.SelfConsistency Require Import ArithmeticDomainDeductions ArithmeticFormulaActions ArithmeticStrongInduction
  ArithmeticReadbackScopeLeaves ArithmeticReadbackScopeNodes ArithmeticWeakScopeSteps ArithmeticReadbackScopeNormalSteps.
Module ArithmeticReadbackScopes.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
  ArithmeticPairDeductions.ArithmeticPairDeductions ArithmeticInductionSyntax.ArithmeticInductionSyntax ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
  ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticFactTransport.ArithmeticFactTransport
  ArithmeticRelativeHornActions.ArithmeticRelativeHornActions ArithmeticRelativeHornCases.ArithmeticRelativeHornCases
  ArithmeticRelativeHornArguments.ArithmeticRelativeHornArguments ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
  ArithmeticStructuralCallBounds.ArithmeticStructuralCallBounds ArithmeticReadbackScopeSyntax.ArithmeticReadbackScopeSyntax
  ArithmeticReadbackScopeBounds.ArithmeticReadbackScopeBounds.
Import ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticStrongInduction.ArithmeticStrongInduction.
Definition point_step G q out V B W R T U k t d v (HC:derives G (Le B W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) d))
  (HF:derives G (fact T (Succ V) (slot (operation q)) [k;t;d;v]))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  derives G (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  destruct q;eapply ArithmeticNormalizedFacts.cases;[|exact MT|exact HF| |exact MT|exact HF| |exact MT|exact HF].
  - split;[exact (ArithmeticWeakScopeSteps.beta_step G out V B W R T U k t d v HC MR MU HB)|].
    split;[exact (ArithmeticWeakScopeSteps.function_step G out V B W R T U k t d v HC MR MU HP HB)|exact tt].
  - split;[exact (ArithmeticReadbackScopeNormalSteps.atomic_step G out V B W R T U k t d v HP HB)|].
    split;[exact (ArithmeticReadbackScopeNodes.node_step G LamNode out V B W R T U k t d v MU HP HB)|].
    split;[exact (ArithmeticReadbackScopeNormalSteps.expansion_step G out V B W R T U k t d v HP HB)|exact tt].
  - split;[exact (ArithmeticReadbackScopeLeaves.leaf_step G false out V B W R T U k t d v HC MR MU)|].
    split;[exact (ArithmeticReadbackScopeLeaves.leaf_step G true out V B W R T U k t d v HC MR MU)|].
    split;[exact (ArithmeticReadbackScopeNodes.node_step G PiNode out V B W R T U k t d v MU HP HB)|].
    split;[exact (ArithmeticReadbackScopeNodes.node_step G AppNode out V B W R T U k t d v MU HP HB)|exact tt].
Defined.
Definition at_step G q out V B W R T U d (HC:derives G (Le B W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
  (HP:derives G (before (property V W T U) d)) : derives G (one_at q out V W T U d).
Proof.
  pose proof (push 3 V G _ HC) as PC.
  pose proof (push 3 V G _ MR) as PR;unfold raise in PR;rewrite model_rename in PR.
  pose proof (push 3 V G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 3 V G _ MT) as PT;unfold raise in PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
  pose proof (push 3 V G _ HP) as PP;unfold raise in PP;rewrite before_rename,property_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_step;[relax PC|relax PR|relax PU|relax PT|relax PP|apply under,here|apply here].
Defined.
Definition all_scoped G V B W R T U (HC:derives G (Le B W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V))) : derives G (All (property V W T U)).
Proof.
  apply course_of_values;[apply joint_bounded|].
  pose proof (renaming _ _ Datatypes.S HC) as PC.
  pose proof (renaming _ _ Datatypes.S MR) as PR;rewrite model_rename in PR.
  pose proof (renaming _ _ Datatypes.S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ Datatypes.S MT) as PT;rewrite ArithmeticNormalizedFacts.model_rename in PT.
  apply all_intro,imp_intro.
  match goal with |-derives ?C _=>assert (HP:derives C
    (before (property (shift_term V) (shift_term W) (shift_term T) (shift_term U)) (Var 0))) by
    (refine (eq_rect _ (fun A=>derives C A) _ _ (past_property V W T U));apply here) end.
  repeat apply and_intro;
    (eapply at_step;[apply under;exact PC|apply under;exact PR|apply under;exact PU|apply under;exact PT|exact HP]).
Defined.
Definition endpoint_scope G q out V B W R T U k t d v (HC:derives G (Le B W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
  (HF:derives G (fact T (Succ V) (slot (operation q)) [k;t;d;v]))
  (HB:derives G (Le (invoke Scope [k;endpoint out t v]) W)) :
  derives G (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  pose proof (all_elim G _ d (all_scoped G V B W R T U HC MR MU MT)) as H;rewrite property_inst in H.
  exact (use_one G q out V W T U k t d v (choose G q out V W T U d H) HF HB).
Defined.
Definition scoped G q out V B W R T U k t d v (HC:derives G (Le (limit B V) W))
  (MR:derives G (model B R (Succ B))) (MU:derives G (model W U (Succ W)))
  (MT:derives G (ArithmeticNormalizedFacts.model V R (Succ B) T (Succ V)))
  (HF:derives G (fact T (Succ V) (slot (operation q)) [k;t;d;v])) :
  derives G (fact U (Succ W) Scope [k;endpoint out t v]).
Proof.
  exact (endpoint_scope G q out V B W R T U k t d v (source_capacity G B V W HC) MR MU MT HF
    (fact_head G q out B V W T k t d v HC HF)).
Defined.
End ArithmeticReadbackScopes.
Print Assumptions ArithmeticReadbackScopes.all_scoped.
Print Assumptions ArithmeticReadbackScopes.scoped.
