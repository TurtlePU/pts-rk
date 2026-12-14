(** Recover destination scope in the original compact worker. The finite
    recovery table is chosen at the price of the three actual fields. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticClauseFormula
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryProgram
 ArithmeticHereditaryFacts ArithmeticHereditaryCarrier ArithmeticTypedEnvironmentSyntax
 ArithmeticPolynomialEnvironmentScopeRecovery ArithmeticUniformRawReplacement ArithmeticFusedZeroSelection
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedAtomicAppendBudget ArithmeticFusedClosureShiftPrice
 ArithmeticFusedClosureShiftModels ArithmeticFusedClosureBudget ArithmeticFusedCapturedMapBudget
 ArithmeticEnvironmentMapProgram.
Module ArithmeticFusedCapturedCompactScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation src:=ArithmeticCheckerFacts.model.
Local Abbreviation hm:=ArithmeticHereditaryFacts.model.
Local Abbreviation hf:=ArithmeticHereditaryFacts.fact.
Local Abbreviation sc:=ArithmeticHereditaryProgram.EnvScope.
Local Abbreviation seed:=ArithmeticFusedClosureShiftPrice.seed.
Local Abbreviation cost:=ArithmeticFusedClosureShiftPrice.cost.
Local Abbreviation budget:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation scoped:=ArithmeticTypedEnvironmentSyntax.scoped.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition inside G K b Y B R V U n k F (models:derives G (ArithmeticFusedClosureShiftModels.models K b Y))
 (mr:derives G (src B R (Succ B))) (mu:derives G (hm V R (Succ B) U (Succ V)))
 (before:derives G (hf U (Succ V) sc [n;k;F])) (depth:derives G (Le n b))
 (arity:derives G (Le k b)) (code:derives G (Le F b)):derives G (scoped K n k F).
Proof.
 pose proof (and_left _ _ _ models) as mk.
 pose proof (and_left _ _ _ (and_right _ _ _ models)) as my.
 eapply (ArithmeticHereditaryCarrier.two_model_fact G (seed b) (worker_bound K)
   (syntax_bound K) (syntax_bound K) (syntax_table K) (syntax_table K) Y (worker_table K)).
 - eapply transitive;[|field models];unfold cost;ArithmeticFusedZeroSelection.pick.
 - apply reflexive.
 - exact (original_model _ _ mk).
 - exact (original_model _ _ mk).
 - exact my.
 - exact (worker_model _ _ mk).
 - eapply (ArithmeticPolynomialEnvironmentScopeRecovery.recover G B R V U (syntax_bound K) (syntax_table K)
     (seed b) Y F n k);[exact mr|exact mu|exact (original_model _ _ mk)|exact my| |exact before|].
   + eapply transitive;[|field models];unfold cost;ArithmeticFusedZeroSelection.pick.
   + eapply transitive;[exact (ArithmeticUniformRawReplacement.environment_bound G b n k F depth arity code)|].
     unfold seed;ArithmeticFusedZeroSelection.pick.
Defined.

Definition recover G J K m B R V U n k F (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (mr:derives G (src B R (Succ B))) (mu:derives G (hm V R (Succ B) U (Succ V)))
 (before:derives G (hf U (Succ V) sc [n;k;F])) (depth:derives G (Le n (budget m)))
 (arity:derives G (Le k (budget m))) (code:derives G (Le F (budget m))):derives G (scoped K n k F).
Proof.
 apply (ArithmeticFusedClosureShiftModels.allocate G J K m (scoped K n k F) room).
 intros H f move Y my;rewrite ArithmeticTypedEnvironmentSyntax.scoped_rename.
 pose proof (move _ mr) as rr;rewrite ArithmeticCheckerFacts.model_rename in rr.
 pose proof (move _ mu) as uu;rewrite ArithmeticHereditaryFacts.model_rename in uu.
 pose proof (move _ before) as scoped0;rewrite ArithmeticHereditaryFacts.fact_rename in scoped0.
 pose proof (move _ depth) as bn;pose proof (move _ arity) as bk;pose proof (move _ code) as bf.
 cbn [rename_formula] in bn,bk,bf;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in bn,bk,bf.
 eapply inside;[exact my|exact rr|exact uu|exact scoped0|exact bn|exact bk|exact bf].
Defined.

Definition unit G J K m B R V U q n k E F c B0 R0 W T
 (room:derives G (ArithmeticFusedRankOneReplaySyntax.room J K m))
 (mr:derives G (src B R (Succ B))) (mu:derives G (hm V R (Succ B) U (Succ V)))
 (raw:derives G (src B0 R0 (Succ B0)))
 (mt:derives G (ArithmeticEnvironmentMapProgram.model W R0 (Succ B0) T (Succ W)))
 (mapped:derives G (ArithmeticEnvironmentMapProgram.fact T (Succ W) c E F))
 (before:derives G (hf U (Succ V) sc [Succ n;k;F]))
 (depth:derives G (Le (Succ n) (budget m))) (arity:derives G (Le k (budget m)))
 (index:derives G (Le (Succ q) m)) (old:derives G (stored (val m) q E)):
 derives G (And (stored (val m) (Succ q) F) (scoped K (Succ n) k F)).
Proof.
 pose proof (ArithmeticFusedCapturedMapBudget.stored G B0 W R0 T c E F (val m) q raw mt mapped old) as small.
 apply and_intro;[exact small|eapply recover;[exact room|exact mr|exact mu|exact before|exact depth|exact arity|]].
 exact (ArithmeticFusedClosureBudget.bound G m (Succ q) F index small).
Defined.
End ArithmeticFusedCapturedCompactScope.
Print Assumptions ArithmeticFusedCapturedCompactScope.recover.
Print Assumptions ArithmeticFusedCapturedCompactScope.unit.
