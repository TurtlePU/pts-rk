# Shared-table bounds for actual auxiliary memory

`NormalizedHornMemoryBounds.rule_memory` bounds one complete auxiliary memory constructor using all premise memories and the existing local-instance fact bound. Readback premises retain their literal meaning. Shifted context lookup and embedded normal domains are charged explicitly.

`table_memory` reconstructs witnesses in dependency order through the actual newest-first Horn table. The exponential is in its row count; `program_count` and the existing enumeration bound give at most `code_limit F` rows. `emitted_memory` and `derivable_memory` apply to the literal existing table/checker. `actual_typing_memory` and `actual_context_memory` transfer the bound to every actual witness using the previously proved syntactic memory uniqueness, without proof irrelevance.

The bound is `(16*(fact_bound F+2))^(code_limit F+1)`. `memory_tower` proves fixed +48 height / +16 seed overhead when F fits a tower and the seed is at least 128. This is a native numerical bound. F is still a supplied local field-code budget, not yet bounded in original source length. No EA deduction, full producer work bound or step-2 completion is claimed.
