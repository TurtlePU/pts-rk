(** Direct-offset endpoint normality for the existing counted Standard setup.
    The source scope model may be larger than the source normalized model. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax ArithmeticStandardOffsetCarrier
 ArithmeticHeadOffsetSetup ArithmeticHeadOffsetOperations ArithmeticWeakOffsetSetup ArithmeticWeakOffsetCarrier
 ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftCoherenceSetup ArithmeticNormalOffsetTransfer.
Module ArithmeticOffsetNormalBridge.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticFormulaActions.ArithmeticFormulaActions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram
 ArithmeticStandardOffsetSetup.ArithmeticStandardOffsetSetup ArithmeticStandardOffsetSyntax.ArithmeticStandardOffsetSyntax.
Definition substitutions P:=ArithmeticWeakOffsetSetup.substitution_setup (weak_setup P).
Definition coherence P:=ArithmeticOffsetSubstitutionSetup.coherence (substitutions P).
Definition original_bound P:=ArithmeticWeakOffsetSetup.out_bound (weak_setup P).
Definition original_table P:=ArithmeticWeakOffsetSetup.out_original (weak_setup P).
Definition capacities P:=And
 (Le (ArithmeticNormalOffsetTransfer.syntax_bound (offset_bound P)) (original_bound P))
 (Le (ArithmeticNormalOffsetTransfer.normal_bound (offset_bound P)) (out_aux_bound P)).
Lemma capacities_rename P f : rename_formula f (capacities P)=capacities (rename_parameters f P).
Proof. unfold capacities;cbn [rename_formula];rewrite ArithmeticNormalOffsetTransfer.syntax_rename,
 ArithmeticNormalOffsetTransfer.normal_rename;reflexivity. Qed.
Definition normal_output G P n k e u b (HM:derives G (conditions P))
 (HC:derives G (capacities P)) (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u))
 (HN:derives G (ArithmeticNormalizedFacts.fact (src_aux P) (Succ (src_bound P)) Normal [n;u]))
 (HO:derives G (shifted P k e u b)) :
 derives G (ArithmeticNormalizedFacts.fact (out_aux P) (Succ (out_aux_bound P)) Normal [Add n e;b]).
Proof.
 pose proof (ArithmeticStandardOffsetCarrier.weak_conditions G P HM) as MW.
 pose proof (ArithmeticWeakOffsetSetup.substitution_conditions G (weak_setup P) MW) as MS.
 exact (ArithmeticNormalOffsetTransfer.construct G true (coherence P) (scope_bound P) (scope_table P)
  (src_bound P) (src_original P) (src_bound P) (src_aux P)
  (original_bound P) (original_table P) (out_aux_bound P) (out_aux P) n k e u b
  (ArithmeticOffsetSubstitutionSetup.coherence_conditions G (substitutions P) MS)
  (ArithmeticStandardOffsetCarrier.scope_model G P HM)
  (ArithmeticStandardOffsetCarrier.source_model G P HM)
  (ArithmeticHeadOffsetOperations.source_to_input G (head_setup P) (insertion_conditions G P HM))
  (ArithmeticStandardOffsetCarrier.source_auxiliary G P HM)
  (ArithmeticWeakOffsetSetup.target_original G (weak_setup P) MW)
  (ArithmeticWeakOffsetSetup.target_auxiliary G (weak_setup P) MW)
  (ArithmeticOffsetSubstitutionSetup.offset_capacity G (substitutions P) MS)
  (ArithmeticOffsetSubstitutionSetup.offset_scope_capacity G (substitutions P) MS)
  (and_left _ _ _ HC) (and_right _ _ _ HC) HK HS HN
  (ArithmeticHeadOffsetOperations.depth_bound G (head_setup P) e (insertion_conditions G P HM) HE) HO).
Defined.
Definition source_scope G P n k e t j u a (HM:derives G (conditions P))
 (HK:derives G (Le k n)) (HE:derives G (Le e (src_bound P)))
 (HS:derives G (scope P n u)) (HF:derives G (source P n t j u))
 (HI:derives G (shifted P k e t a)) :
 derives G (fact (original_table P) (Succ (original_bound P)) Scope [Add n e;a]).
Proof.
 exact (ArithmeticWeakOffsetCarrier.scope G (weak_setup P) n k e t a
  (ArithmeticStandardOffsetCarrier.weak_conditions G P HM) HK
  (ArithmeticHeadOffsetOperations.depth_bound G (head_setup P) e (insertion_conditions G P HM) HE)
  (ArithmeticStandardOffsetCarrier.source_scope G P n t j u HM HF HS) HI).
Defined.
End ArithmeticOffsetNormalBridge.
Print Assumptions ArithmeticOffsetNormalBridge.normal_output.
Print Assumptions ArithmeticOffsetNormalBridge.source_scope.
