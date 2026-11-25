(** Observe a fixed counted standard reduction back in the physical prefix.
    Its certificate can be chosen independently at every reached depth. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetSetup ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier
 ArithmeticStandardReadbackBudget ArithmeticFixedStandardReadback ArithmeticOffsetReadbackInput ArithmeticRelativeModelCarrier ArithmeticReadbackWitness
 ArithmeticElementaryNaturalityResult ArithmeticModelCarrier ArithmeticOffsetReadback ArithmeticReadbackStandard ArithmeticReadbackStandardOutput ArithmeticReadbackCostProgram
 ArithmeticFusedIndexedApplicationRead.
Module ArithmeticFusedIndexedApplicationReplay.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Module Q:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Module P:=ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup.
Module S0:=ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.
Module C:=ArithmeticStandardOffsetCarrier.ArithmeticStandardOffsetCarrier.
Module B:=ArithmeticFixedStandardReadback.ArithmeticFixedStandardReadback.
Module X:=ArithmeticOffsetReadback.ArithmeticOffsetReadback.
Local Abbreviation count q n t j u:=(S0.source (Q.standards q) n t j u).
Local Abbreviation small:=Q.src_bound.
Local Abbreviation norm q n t:=(ArithmeticNormalizedFacts.fact (Q.src_aux q) (Succ (small q)) ArithmeticNormalizedProgram.Normal [n;t]).
Definition fields p n t j u (i:nat):=match i with
 |0|2=>P.src_bound p|1=>P.src_original p|3=>P.src_aux p|4=>P.old_path_bound p|5=>P.old_path_table p
 |6=>P.old_standard_bound p|7=>P.old_standard_table p|8=>n|9=>t|10=>j|_=>u end.
Definition receipt G q n t d u K (p:=Q.standards q) (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (costs:derives G (ArithmeticReadbackCostProgram.model (X.cost p) (P.src_original p) (Succ (P.src_bound p)) K))
 (rr:derives G (ArithmeticNormalizedFacts.fact (Q.src_aux q) (Succ (small q)) ArithmeticNormalizedProgram.ReadN [n;t;d;u])):
 derives G (ArithmeticReadbackStandardOutput.result (X.standard p K) true n t d u).
Proof.
 pose proof (ArithmeticTypingOffsetSetup.standard_conditions _ _ m) as mp.
 pose proof (ArithmeticOffsetReadbackInput.source_capacity _ _ _ (ArithmeticTypingOffsetSetup.readback_input_capacity _ _ m)) as fit.
 eapply ArithmeticReadbackStandard.construct;[apply X.ready;[exact mp|exact (ArithmeticTypingOffsetSetup.readback_preconditions _ _ m)|exact costs]|].
 exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.ReadN _ fit fit
  (ArithmeticTypingOffsetSetup.source_original _ _ m) (C.source_model _ _ mp)
  (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m) (C.source_auxiliary _ _ mp) rr).
Defined.
Definition recover G q n t j u (p:=Q.standards q) (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (old:derives G (count q n t j u)) (scope:derives G (fact (Q.src_original q) (Succ (small q)) Scope [n;t])) (nu:derives G (norm q n u))
 (bs:derives G (Le (B.destination_bound n t j) (small q))) (bn:derives G (Le (B.normalized_bound n t j) (small q))):
 derives G (ArithmeticReadbackWitness.witness (small q) (Q.src_aux q) n t u).
Proof.
 pose proof (ArithmeticTypingOffsetSetup.standard_conditions _ _ m) as mp.
 pose proof (ArithmeticTypingOffsetSetup.source_original _ _ m) as mo. pose proof (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m) as mn.
 pose proof (ArithmeticOffsetReadbackInput.source_capacity _ _ _ (ArithmeticTypingOffsetSetup.readback_input_capacity _ _ m)) as fit.
 assert (row:derives G (ArithmeticStandardReadbackBudget.inputs (fields p n t j u))).
 { apply and_intro;[|exact (ArithmeticRelativeModelCarrier.two_model_fact G _ _ _ _ _ _ _ _ ArithmeticNormalizedProgram.Normal _ fit fit
     mo (C.source_model _ _ mp) mn (C.source_auxiliary _ _ mp) nu)].
 apply and_intro;[exact (C.source_model _ _ mp)|apply and_intro;[exact (C.source_auxiliary _ _ mp)|]].
 apply and_intro;[exact (P.source_path _ _ mp)|apply and_intro;[exact (P.source_standard _ _ mp)|]].
 apply and_intro;[|exact old].
 exact (ArithmeticModelCarrier.original_fact _ _ _ _ _ Scope _ fit mo (C.source_model _ _ mp) scope).
 }
 pose proof (B.construct G (fields p n t j u) _ _ _ _ row mo mn bs bn) as out.
 unfold B.result in out;eapply ex_elim;[exact out|].
 unfold shift_formula;rewrite ArithmeticReadbackWitness.witness_rename.
 eapply ArithmeticReadbackWitness.introduce;eapply and_right;apply here.
Defined.
End ArithmeticFusedIndexedApplicationReplay.
Print Assumptions ArithmeticFusedIndexedApplicationReplay.receipt.
Print Assumptions ArithmeticFusedIndexedApplicationReplay.recover.
