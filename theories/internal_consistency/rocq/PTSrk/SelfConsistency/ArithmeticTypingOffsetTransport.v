(** Fixed-model lookup, binder and readback transport for the typing induction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticOffsetContextData ArithmeticOffsetContextInvariant ArithmeticOffsetContextCoding ArithmeticOffsetLookupSyntax
 ArithmeticIndexOffset ArithmeticOffsetReadback ArithmeticOffsetReadbackBudget ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.
Module ArithmeticTypingOffsetTransport.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters
 ArithmeticTypingOffsetSetup.ArithmeticTypingOffsetSetup ArithmeticTypingOffsetModels.ArithmeticTypingOffsetModels.
Definition cutoff G P n D k E (HM:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E)) :
 derives G (Le k n).
Proof. eapply and_left;exact (ArithmeticOffsetContextInvariant.valid G (contexts P) (insert_table P)
 n D k E (insertion_model G P HM) (context_conditions G P HM) HI). Defined.
Definition lift_insertion G P n D k E A B (HM:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
 (HD:derives G (fact (scope_table P) (Succ (scope_bound P)) Context [Succ n;binary GExtend D A]))
 (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;A;B])) :
 derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P))
 (Succ n) (binary GExtend D A) (Succ k) (binary GExtend E B)).
Proof. exact (ArithmeticOffsetContextCoding.lift G (contexts P) (insert_table P) n D k E A B
 (insertion_model G P HM) (context_conditions G P HM) (context_room G P HM) (context_coding G P HM) HI HD HS). Defined.
Definition lookup_transport G P n D k E i t u j (HM:derives G (conditions P))
 (HI:derives G (ArithmeticOffsetContextData.insertion (insert_table P) (Succ (context_bound P)) n D k E))
 (HL:derives G (fact (src_original P) (Succ (src_bound P)) Lookup [D;i;t]))
 (HS:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;u]))
 (HJ:derives G (ArithmeticIndexOffset.offset k (amount P) i j)) :
 derives G (fact (out_original P) (Succ (out_bound P)) Lookup [E;j;u]).
Proof.
 pose proof (ArithmeticOffsetContextInvariant.valid G (contexts P) (insert_table P) n D k E
 (insertion_model G P HM) (context_conditions G P HM) HI) as HV.
 exact (ArithmeticOffsetLookupSyntax.use_map G (substitutions P) (scope_bound P) (scope_table P)
 (out_bound P) (out_original P) D E k (amount P) i t j u
 (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ HV))) (amount_input_bound G P HM)
 (old_scope_fact G P Lookup _ HM HL) HJ HS).
Defined.
Definition readback_transport G P n k t d v a b (HM:derives G (conditions P)) (HK:derives G (Le k n))
 (HF:derives G (fact (src_aux P) (Succ (src_bound P)) (slot ReadN) [n;t;d;v]))
 (HA:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;t;a]))
 (HB:derives G (fact (offset_table P) (Succ (offset_bound P)) Shift [k;amount P;v;b])) :
 derives G (ArithmeticOffsetReadbackBudget.result (standards P) n (amount P) a b (out_aux_bound P) (out_aux P)).
Proof. exact (ArithmeticOffsetReadback.from_readback G (standards P) (src_bound P) (src_original P) (src_aux P)
 n k (amount P) t d v a b (out_bound P) (out_original P) (out_aux_bound P) (out_aux P)
 (standard_conditions G P HM) (readback_preconditions G P HM) (source_original G P HM) (source_auxiliary G P HM)
 (readback_input_capacity G P HM) HK (amount_capacity G P HM) HF HA HB
 (target_original G P HM) (target_auxiliary G P HM) (readback_syntax_capacity G P HM) (readback_auxiliary_capacity G P HM)). Defined.
End ArithmeticTypingOffsetTransport.
Print Assumptions ArithmeticTypingOffsetTransport.lift_insertion.
Print Assumptions ArithmeticTypingOffsetTransport.lookup_transport.
Print Assumptions ArithmeticTypingOffsetTransport.readback_transport.
