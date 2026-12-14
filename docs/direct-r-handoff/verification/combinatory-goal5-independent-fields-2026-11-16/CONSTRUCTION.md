# Independent bounds for complete auxiliary fields

Step 2 remains open. Three new modules reuse the existing complete typing-memory
representation and its field coverage. Two existing profile proofs are shortened;
their 23 public declarations are unchanged.

`NormalizedMemoryFields` proves that the existing context_memory/typing_memory
satisfies the independent Safe invariant from grade support. Classifiers, normal
argument typing, raw/normal domains, and context declaration payloads are retained.
Normalized binder contexts remove the old original-context-conversion argument.
It derives normal memory and all-reduct bounds with the existing tower height R+1.

`NormalizedEnvironmentAllowance` derives image rank bounds using the actual
auxiliary environments and independent rank substitution/uniqueness. Its normal
and raw replacement interfaces retain actual auxiliary typing and an allowance
bound, with no original RankSafe premise.

`NormalizedFieldResources` covers actual raw replacement, all descendants of the
existing substituted typing memory, and transported readback fuel/normal terms.
It retains the existing field_cap = tower(R+1,2*M*M+2). These are local bounds;
they do not bound every newly constructed auxiliary proof from binary source L.

NormalizedNativeProfile.supported_profile now uses the independent profile directly.
SubstitutedFieldResources.normal_replacement_profile uses the auxiliary environment
allowance. Existing theorem statements and compatibility results are preserved.
Pruning, source-trace resources and binary producer queries are included in fresh
acceptance. The original checkers/strong workers/source/PTS/A/C/J and note/PDF are
unchanged. Full repository CI is not claimed.

The whole coded auxiliary construction, bounded coded memory confluence/lifting,
path assembly and complete grade comparisons remain. Actual EA bounded soundness
and literal fully relativized C^(2S) deductions are still required.
The archived one-step allowance prototype is an uncompiled continuation draft.
