(** Count-preserving offset evaluation supplies an actual bounded ReadN
    witness in prescribed destination models. All offset models stay fixed. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticStandardProgram ArithmeticHeadPathProgram ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax
 ArithmeticStandardOffsetCarrier ArithmeticStandardOffset ArithmeticWeakOffsetSetup
 ArithmeticOffsetNormalBridge ArithmeticUniformStandardBound ArithmeticStandardReadbackBudget ArithmeticFixedStandardReadback.
Module ArithmeticOffsetStandardReadback.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax
 ArithmeticOffsetNormalBridge.ArithmeticOffsetNormalBridge.
Definition fields P n e a j b i:=match i with
 | 0=>original_bound P | 1=>original_table P | 2=>out_aux_bound P | 3=>out_aux P
 | 4=>new_path_bound P | 5=>new_path_table P | 6=>new_standard_bound P | 7=>new_standard_table P
 | 8=>Add n e | 9=>a | 10=>j | _=>b end.
Definition input G P n k e t j u a b (HM:derives G (conditions P))
 (HC:derives G (capacities P)) (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u)) (HF:derives G (source P n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact (src_aux P) (Succ (src_bound P)) Normal [n;u]))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b)) :
 derives G (ArithmeticStandardReadbackBudget.inputs (fields P n e a j b)).
Proof.
 pose proof (ArithmeticStandardOffsetCarrier.weak_conditions G P HM) as MW.
 unfold ArithmeticStandardReadbackBudget.inputs;apply and_intro.
 - unfold ArithmeticUniformStandardBound.inputs;cbn [fields].
   apply and_intro;[exact (ArithmeticWeakOffsetSetup.target_original G (weak_setup P) MW)|].
   apply and_intro;[exact (ArithmeticWeakOffsetSetup.target_auxiliary G (weak_setup P) MW)|].
   apply and_intro;[exact (target_path G P HM)|].
   apply and_intro;[exact (target_standard G P HM)|].
   apply and_intro;[exact (ArithmeticOffsetNormalBridge.source_scope G P n k e t j u a HM HK HE HS HF HI)|].
   exact (ArithmeticStandardOffset.transport G P n k e t j u a b HM HK HE HS HF HI HO).
 - exact (ArithmeticOffsetNormalBridge.normal_output G P n k e u b HM HC HK HE HS HN HO).
Defined.
Definition construct G P n k e t j u a b W U Z Q
 (HM:derives G (conditions P)) (HC:derives G (capacities P))
 (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u)) (HF:derives G (source P n t j u))
 (HN:derives G (ArithmeticNormalizedFacts.fact (src_aux P) (Succ (src_bound P)) Normal [n;u]))
 (HI:derives G (shifted P k e t a)) (HO:derives G (shifted P k e u b))
 (MU:derives G (model W U (Succ W)))
 (MQ:derives G (ArithmeticNormalizedFacts.model Z U (Succ W) Q (Succ Z)))
 (CW:derives G (Le (ArithmeticFixedStandardReadback.destination_bound (Add n e) a j) W))
 (CZ:derives G (Le (ArithmeticFixedStandardReadback.normalized_bound (Add n e) a j) Z)) :
 derives G (ArithmeticFixedStandardReadback.result (Add n e) a j b W U Z Q).
Proof.
 exact (ArithmeticFixedStandardReadback.construct G (fields P n e a j b) W U Z Q
  (input G P n k e t j u a b HM HC HK HE HS HF HN HI HO) MU MQ CW CZ).
Defined.
End ArithmeticOffsetStandardReadback.
Print Assumptions ArithmeticOffsetStandardReadback.input.
Print Assumptions ArithmeticOffsetStandardReadback.construct.
