From PTSrk.ExplicitPTS.research Require RadixFinalPorts.
From PTSrk.ExplicitPTS.research Require Export RadixFiniteCatalog.

#[export] Instance inv_NetWords_head:alphabet NetWords.head.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRecord_phase:alphabet RadixBackendRecord.phase.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRecord_cursor:alphabet RadixBackendRecord.cursor.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRecord_small:alphabet RadixBackendRecord.small.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRecord_symbol:alphabet RadixBackendRecord.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRows_side:alphabet RadixBackendRows.side.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRows_local:alphabet RadixBackendRows.local.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRows_label:alphabet RadixBackendRows.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendFrameBits_op:alphabet RadixBackendFrameBits.op.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendFrameBits_label:alphabet RadixBackendFrameBits.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_Framing_kind:alphabet Framing.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendFrame_control:alphabet RadixBackendFrame.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendFrame_label:alphabet RadixBackendFrame.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendScopeOrder_command:alphabet RadixBackendScopeOrder.command.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendScope_scope_class:alphabet RadixBackendScope.scope_class.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendScope_control:alphabet RadixBackendScope.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendScope_label:alphabet RadixBackendScope.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendSyntax_degree:alphabet RadixBackendSyntax.degree.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendSyntax_control:alphabet RadixBackendSyntax.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendSyntax_label:alphabet RadixBackendSyntax.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRelocate_control:alphabet RadixBackendRelocate.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendRelocate_label:alphabet RadixBackendRelocate.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandForest_role:alphabet RadixOperandForest.role.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandPorts_cmd:alphabet RadixOperandPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandInstall_label:alphabet RadixOperandInstall.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandCopy_cmd:alphabet RadixOperandCopy.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandShare_adapter:alphabet RadixOperandShare.adapter.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandShare_label:alphabet RadixOperandShare.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_ClosedTarget_op:alphabet ClosedTarget.op.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandEvents_form:alphabet RadixOperandEvents.form.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandEventPorts_cmd:alphabet RadixOperandEventPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandScalarPorts_state:alphabet RadixOperandScalarPorts.state.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandScalar_transform:alphabet RadixOperandScalar.transform.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandScalar_header:alphabet RadixOperandScalar.header.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandScalarPorts_symbol:alphabet RadixOperandScalarPorts.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandTokenMachine_cmd:alphabet RadixOperandTokenMachine.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandTokenHost_ctrl:alphabet RadixOperandTokenHost.ctrl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandTokenHost_label:alphabet RadixOperandTokenHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandOwner_cmd:alphabet RadixOperandOwner.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixArgumentMachine_role:alphabet RadixArgumentMachine.role.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixArgumentMachine_atom:alphabet RadixArgumentMachine.atom.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixArgumentMachine_cmd:alphabet RadixArgumentMachine.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixArgumentRead_cmd:alphabet RadixArgumentRead.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixArgumentHost_ctrl:alphabet RadixArgumentHost.ctrl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixArgumentHost_label:alphabet RadixArgumentHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixInternPorts_label:alphabet RadixInternPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixInternScan_control:alphabet RadixInternScan.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixInternScan_label:alphabet RadixInternScan.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixInternNumber_cmd:alphabet RadixInternNumber.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixInternNumber_label:alphabet RadixInternNumber.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSpanNumber_cmd:alphabet RadixSpanNumber.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSpanNumber_label:alphabet RadixSpanNumber.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSpanWalk_cmd:alphabet RadixSpanWalk.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSpanWalk_label:alphabet RadixSpanWalk.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixJointNameHost_cmd:alphabet RadixJointNameHost.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixJointNameHost_label:alphabet RadixJointNameHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixDepthMax_label:alphabet RadixDepthMax.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixDepthPorts_cmd:alphabet RadixDepthPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixDepthPorts_label:alphabet RadixDepthPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixDepthHost_label:alphabet RadixDepthHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendExtent_stage:alphabet RadixBackendExtent.stage.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendExtent_control:alphabet RadixBackendExtent.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendExtent_label:alphabet RadixBackendExtent.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendIndexed_control:alphabet RadixBackendIndexed.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBackendIndexed_label:alphabet RadixBackendIndexed.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRAMTrie_control:alphabet RadixRAMTrie.control.
Proof. finite_catalog. Defined.
