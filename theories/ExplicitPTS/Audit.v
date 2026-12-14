From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Demands Checker
  ClosedTarget Projection Intervals PairSchedule BlockNames Streaming FileCosts Serial Framing ErasureIndex MarkedCheck Views Routing PairTest GlobalNames WordBounds RAMLinear ParallelJudgments PRAMTables PRAMClosed PRAMCompare NetBits NetExchange
  RecordContents RecordCodec VectorMachine PRAMCatalog PRAMPaths PRAMBorrow NetAccess NetALU RAMScopeLanes ParallelRanks.

From PTSrk.ExplicitPTS Require Import TreeSpine FileRanks RAMEraseStorage FrameDriver GroupMachine RangeMachine RankQueries
  PRAMFile PRAMBudget NetPrefix NetCount NetScheduleBound.

From PTSrk.ExplicitPTS Require Import RankCoverage RankComputed HeadProgram MachinePorts PRAMCompact PRAMPacking
  PRAMSegments PRAMNamePorts RAMEraseProgram RAMForestParent NetFraming.

From PTSrk.ExplicitPTS Require Import FileRankDriver RAMForestDriver RAMForestScope TreeEncoding TreeFramed TreeScopeInput TreeRelocation TreeDriver TreeLandmarks TreeScopeBanks TreeScopeDriver RequestSlots RequestSources RequestFormat PRAMMatrixFile PRAMControllerRun PRAMSourceCode PRAMStepMark PRAMStepBudget NetEmit.

From PTSrk.ExplicitPTS Require Import PRAMTheorem PRAMPortInteraction PRAMInteraction PRAMPortBook NetPortBalanced PRAMFiniteOutput PRAMInputFrontier NetPortReachable RAMPortGenerated RequestMachine PRAMCompactMachine PRAMTreeMachine.

(** Intermediate refinements and independent bounds included in the recursive library audit. *)
From PTSrk.ExplicitPTS Require Import
  NetControllerRun NetInteraction NetSearchWidth PRAMIntegratedDeterminism PRAMPhysicalInteraction PRAMQuotedSafety.

Print Assumptions Paths.valid.
Print Assumptions Paths.certificate_conversion.
Print Assumptions Judgment.judgment.
Print Assumptions Judgment.erasure_lifting.
Print Assumptions Judgment.unique_result.
Print Assumptions Demands.expected_types.
Print Assumptions TheoremFile.checked_file.
Print Assumptions TheoremFile.eliminate_globals.
Print Assumptions TheoremFile.one_entry.
Print Assumptions Checker.verify_spec.
Print Assumptions Checker.verify_file_spec.
Print Assumptions Checker.path_pair_spec.
Print Assumptions Streaming.inline_comparison.
Print Assumptions Projection.substitution_agreement.
Print Assumptions ClosedTarget.first_occurrence.
Print Assumptions ClosedTarget.one_test_per_pair.
Print Assumptions PairSchedule.indexed_pair_agrees.
Print Assumptions PairSchedule.pair_schedule.
Print Assumptions BlockNames.two_blocks_exact.
Print Assumptions FileCosts.expanded_words.
Print Assumptions FileCosts.statement_length_bound.
Print Assumptions FileCosts.batch_slots_bound.
Print Assumptions Serial.serial_lower_bound.
Print Assumptions Serial.malformed_word_work.
Print Assumptions Framing.framing_exact.
Print Assumptions Framing.bounded_push.
Print Assumptions ErasureIndex.indexed_erasure.
Print Assumptions ErasureIndex.index_space.
Print Assumptions MarkedCheck.match_mark_spec.
Print Assumptions Views.check_tree_spec.
Print Assumptions FileCosts.file_batch_slots.
Print Assumptions Routing.exchange_exact.
Print Assumptions Routing.zip_cost.
Print Assumptions PairTest.preprocessed_pair.
Print Assumptions GlobalNames.compact_pair.

Print Assumptions BorrowedCursor.comparison.
Print Assumptions MarkedCursor.marked_work.
Print Assumptions MarkedCursor.named_mark.
Print Assumptions CompactViews.compact_decision.
Print Assumptions CompactMachine.execution_bounds.
Print Assumptions CompactRefinement.file_charge_identity.
Print Assumptions CompactScope.word_file_check.
Print Assumptions WordBounds.compact_verification.
Print Assumptions WordBounds.statement_length_bound.
Print Assumptions RAMScope.raw_tree_checker.
Print Assumptions PRAMTables.name_table_pram.
Print Assumptions PRAMClosed.scope_table_pram.
Print Assumptions PRAMCompare.prepared_substitution.
Print Assumptions NetWords.serial_word_bank.
Print Assumptions NetBits.serial_bit_bank.
Print Assumptions NetBits.serial_bit_reject.
Print Assumptions NetExchange.partner_stage.

Print Assumptions RAMLinear.tree_verification.
Print Assumptions RAMScope.decode_exact.
Print Assumptions ParallelJudgments.file_independence.
Print Assumptions ParallelJudgments.rank_file_budget.

Print Assumptions RAMFrameLanes.frame_schedule.
Print Assumptions RAMParents.parent_construction.
Print Assumptions RAMScopeLanes.scoped_flag.
Print Assumptions PRAMClassifyProgram.pair_program.
Print Assumptions PRAMCatalog.compact_schedule_size.
Print Assumptions PRAMPaths.paths_bit.
Print Assumptions PRAMMarkProgram.arrow_pram.
Print Assumptions PRAMBorrow.inline_demand_pram.
Print Assumptions PRAMInlineProgram.inline_term_pram.
Print Assumptions ParallelRanks.rank_pram.
Print Assumptions RankLayout.grouping_cost.
Print Assumptions RecordDecision.rank_input.
Print Assumptions RecordDecision.descriptor_agreement.
Print Assumptions FileDecision.proof_checks.
Print Assumptions SortingNetwork.bitonic_sort.
Print Assumptions BatchMemory.gather_exact.
Print Assumptions BatchMemory.scatter_exact.
Print Assumptions VectorMachine.vector_stage.
Print Assumptions NetWords.rule_integrity.
Print Assumptions NetCompare.comparator_layer.
Print Assumptions NetControl.sort_trace.
Print Assumptions NetControl.sort_budget.
Print Assumptions NetPropagate.propagation_trace.
Print Assumptions NetPropagate.propagation_budget.
Print Assumptions NetAccess.read_batch.
Print Assumptions NetAccess.exclusive_write.

Print Assumptions RecordContents.full_decision.
Print Assumptions RecordCodec.record_roundtrip.
Print Assumptions RAMDeclarations.global_statement.
Print Assumptions RAMDeclarations.lookup_slot.
Print Assumptions NetALU.instruction_trace.


Print Assumptions TreePlan.tree_decision.
Print Assumptions TreePlan.tree_workload.
Print Assumptions TreeSpine.spine_checks.
Print Assumptions FrameDriver.frame_from_words.
Print Assumptions RAMEraseStorage.full_arena.
Print Assumptions OperandArena.raw_target.
Print Assumptions GroupMachine.grouped_bank.
Print Assumptions RangeMachine.parallel_bounds.
Print Assumptions RankBlocks.build_levels.
Print Assumptions RankQueries.run_queries.
Print Assumptions FileRanks.proof_rank.
Print Assumptions PRAMTrails.physical_paths.
Print Assumptions PRAMFile.file_fleet.
Print Assumptions PRAMPhysicalBudget.physical_file_budget.
Print Assumptions NetInput.balanced_schedule.
Print Assumptions NetInput.serial_bits_to_schedule.
Print Assumptions NetScheduleBound.computation_cost.
Print Assumptions NetCount.physical_length.
Print Assumptions RankCoverage.file_with_computed_ranks.
Print Assumptions RankComputed.computed_rank_program.
Print Assumptions HeadProgram.prepared_heads.
Print Assumptions MachinePorts.relocated.
Print Assumptions PRAMCompact.compact_decision.
Print Assumptions PRAMCompact.compact_phases.
Print Assumptions PRAMPacking.run_layout.
Print Assumptions PRAMSegments.segmented_prefix.
Print Assumptions PRAMNamePorts.level_port.
Print Assumptions RAMEraseProgram.erased_banks.
Print Assumptions RAMForestParent.parent_program.
Print Assumptions NetFraming.balanced_frame.
Print Assumptions NetFraming.framed_serial_bits.

Print Assumptions FileRankDriver.words_to_ranks.
Print Assumptions FileRankDriver.physical_file_ranks.
Print Assumptions RAMForestDriver.preprocessing_from_words.
Print Assumptions RAMForestScope.scope_execute.
Print Assumptions TreeEncoding.scratch_decision_at.
Print Assumptions TreeFramed.framed_claim.
Print Assumptions TreeScopeInput.scoped_original.
Print Assumptions TreeRelocation.scratch_rows.
Print Assumptions TreeDriver.tree_move_program.
Print Assumptions TreeLandmarks.tree_landmarks.
Print Assumptions TreeScopeBanks.tree_scope.
Print Assumptions TreeScopeDriver.scope_run.
Print Assumptions RequestSlots.row_axis_value.
Print Assumptions RequestSources.source_value.
Print Assumptions RequestFormat.word.
Print Assumptions PRAMMatrixFile.selected_pair.
Print Assumptions PRAMControllerRun.controller_answer.
Print Assumptions PRAMControllerRun.controller_cost.
Print Assumptions PRAMSourceCode.rank_code.
Print Assumptions PRAMStepMark.step_verified.
Print Assumptions PRAMStepBudget.step_capacity.
Print Assumptions NetEmit.emit_program.

Print Assumptions PRAMTheorem.parallel_verification.
Print Assumptions PRAMPortInteraction.verification.
Print Assumptions PRAMInteraction.head_only_lower_bound.
Print Assumptions PRAMPortBook.signature.
Print Assumptions NetPortBalanced.balanced_rate.
Print Assumptions PRAMFiniteOutput.readback.
Print Assumptions PRAMInputFrontier.serial_rounds.
Print Assumptions NetPortReachable.stream.
Print Assumptions RAMPortGenerated.net_generated.
Print Assumptions RequestMachine.publish_requests.
Print Assumptions PRAMCompactMachine.from_words.
Print Assumptions PRAMTreeMachine.from_words.
