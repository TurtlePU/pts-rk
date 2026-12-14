(** Original Shift leaves preserve atomic normality. The input normal
    leaf supplies its actual original Scope guard, and full Scope preservation
    supplies the output guard before constructing the new normal fact. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
  ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCallSyntax ArithmeticHornProofs ArithmeticClauseFormula
  ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticGroundHornSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
  ArithmeticHornCases ArithmeticClauseArguments ArithmeticFactTransport ArithmeticShiftScope ArithmeticScopeWeakeningSteps
  ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticNormalConstructors ArithmeticNormalViews ArithmeticNormalCallBounds.
Module ArithmeticNormalShiftLeaves.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
  ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
  ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCallSyntax.ArithmeticCallSyntax
  ArithmeticHornProofs.ArithmeticHornProofs ArithmeticClauseFormula.ArithmeticClauseFormula
  ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
  ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
  ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
  ArithmeticFactTransport.ArithmeticFactTransport ArithmeticShiftScope.ArithmeticShiftScope
  ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticNormalizedFacts.ArithmeticNormalizedFacts
  ArithmeticNormalConstructors.ArithmeticNormalConstructors ArithmeticNormalViews.ArithmeticNormalViews
  ArithmeticNormalCallBounds.ArithmeticNormalCallBounds.
Definition leaf_step G c args variable a b V W R T n k t u
  (EH:head c=invoke Shift args) (EI:nth 1 args Zero=unary (leaf_tag variable) a) (EO:nth 2 args Zero=unary (leaf_tag variable) b)
  (HL:derives G (ArithmeticCheckerFacts.model W R (Succ W))) (HM:derives G (model V R (Succ W) T (Succ V)))
  (HN:derives G (fact T (Succ V) AtomicNormal [n;t]))
  (HF:derives G (ArithmeticCheckerFacts.fact R (Succ W) Shift [k;t;u]))
  (HB:derives G (Le (invoke Scope [Succ n;u]) W)) (HC:derives G (Le (both_head (Succ n) u) V)) :
  branch c G W R (Succ W) (invoke Shift [k;t;u]) (fact T (Succ V) AtomicNormal [Succ n;u]).
Proof.
  set (m:=local_count c).
  pose proof (push m W G _ HL) as Hsource;unfold raise in Hsource;rewrite ArithmeticCheckerFacts.model_rename in Hsource.
  pose proof (push m W G _ HM) as Hmodel;unfold raise in Hmodel;rewrite model_rename in Hmodel.
  pose proof (push m W G _ HN) as Hnormal;unfold raise in Hnormal;rewrite fact_rename in Hnormal;cbn [map] in Hnormal.
  pose proof (push m W G _ HF) as Hshift;unfold raise in Hshift;rewrite ArithmeticCheckerFacts.fact_rename in Hshift;cbn [map] in Hshift.
  pose proof (push m W G _ HB) as Hscopebound;unfold raise in Hscopebound;cbn [rename_formula] in Hscopebound;rewrite invoke_rename in Hscopebound;cbn [map rename_term] in Hscopebound.
  pose proof (push m W G _ HC) as Hbound;unfold raise in Hbound;cbn [rename_formula] in Hbound;rewrite both_rename in Hbound.
  unfold branch;fold m;unfold raise;rewrite fact_rename;cbn [map rename_term].
  match goal with |-derives ?Ctx _=>
    pose proof (argument Ctx c R (Succ W) Shift args [k;t;u] 1 EH (here _ _)) as HI;
    pose proof (argument Ctx c R (Succ W) Shift args [k;t;u] 2 EH (here _ _)) as HO
  end.
  rewrite EI in HI;rewrite EO in HO;cbn [nth] in HI,HO;fold m in HI,HO.
  eapply (transport _ _ _ _ [Succ (up m n);unary (leaf_tag variable) b]);
    [split;[apply eq_reflexivity|split;[exact HO|exact tt]]|].
  eapply (leaf _ variable);[apply under;exact Hmodel| |].
  - eapply scope_shift;[apply under;exact Hsource| | |].
    + eapply (leaf_scope _ variable);[apply under;exact Hmodel|].
      eapply transport;[|apply under;exact Hnormal].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HI|exact tt]].
    + eapply transport;[|apply under;exact Hshift].
      split;[apply eq_reflexivity|split;[apply symmetry;exact HI|split;[apply symmetry;exact HO|exact tt]]].
    + eapply ArithmeticScopeWeakeningSteps.query_bound;[exact HO|apply under;exact Hscopebound].
  - eapply transitive;[exact (kind_bound _ false _ _)|].
    eapply equal_bound;[exact HO|apply under;exact Hbound].
Defined.
End ArithmeticNormalShiftLeaves.
Print Assumptions ArithmeticNormalShiftLeaves.leaf_step.
