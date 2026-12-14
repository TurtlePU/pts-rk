From PTSrk.ExplicitPTS.research Require RadixFinalPorts.
From PTSrk.ExplicitPTS.research Require Export RadixProgramAlphabet.

#[export] Instance inv_RadixScatterNextAtlasHost_frame:alphabet RadixScatterNextAtlasHost.frame.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAtlasHost_symbol:alphabet RadixScatterNextAtlasHost.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAtlasCut_cmd:alphabet RadixScatterNextAtlasCut.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAtlasCut_symbol:alphabet RadixScatterNextAtlasCut.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextFlatten_cmd:alphabet RadixScatterNextFlatten.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextFlatten_symbol:alphabet RadixScatterNextFlatten.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextEnumerate_cmd:alphabet RadixScatterNextEnumerate.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextEnumerate_symbol:alphabet RadixScatterNextEnumerate.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAtlasRows_cmd:alphabet RadixScatterNextAtlasRows.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAtlasRows_symbol:alphabet RadixScatterNextAtlasRows.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextDonor_cmd:alphabet RadixScatterNextDonor.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextDonor_symbol:alphabet RadixScatterNextDonor.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextProbe_cmd:alphabet RadixScatterNextProbe.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextProbe_symbol:alphabet RadixScatterNextProbe.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextGeometry_state:alphabet RadixScatterNextGeometry.state.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextGeometry_column:alphabet RadixScatterNextGeometry.column.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextGeoPorts_cmd:alphabet RadixScatterNextGeoPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextEmit_cmd:alphabet RadixScatterNextEmit.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextEmit_symbol:alphabet RadixScatterNextEmit.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextRender_cmd:alphabet RadixScatterNextRender.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextRender_symbol:alphabet RadixScatterNextRender.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPacking_kind:alphabet RadixScatterNextPacking.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPacking_control:alphabet RadixScatterNextPacking.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPacking_symbol:alphabet RadixScatterNextPacking.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextShared_symbol:alphabet RadixScatterNextShared.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextTemplates_skip:alphabet RadixScatterNextTemplates.skip.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextTemplates_cmd:alphabet RadixScatterNextTemplates.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextTemplates_symbol:alphabet RadixScatterNextTemplates.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPackBanks_cmd:alphabet RadixScatterNextPackBanks.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPackBanks_symbol:alphabet RadixScatterNextPackBanks.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextLaunch_cmd:alphabet RadixScatterNextLaunch.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextLaunch_symbol:alphabet RadixScatterNextLaunch.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAtlasCopy_cmd:alphabet RadixScatterNextAtlasCopy.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextDistribute_cmd:alphabet RadixScatterNextDistribute.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextDistribute_symbol:alphabet RadixScatterNextDistribute.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextClock_cmd:alphabet RadixScatterNextClock.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextMaster_cmd:alphabet RadixScatterNextMaster.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextMaster_symbol:alphabet RadixScatterNextMaster.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixMasterPorts_label (b:nat):alphabet (RadixMasterPorts.label b).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSeedFeed_cmd:alphabet RadixSeedFeed.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixExecutePorts_label (b:nat):alphabet (RadixExecutePorts.label b).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixVerdictWire_dat:alphabet RadixVerdictWire.dat.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixVerdictWire_reply:alphabet RadixVerdictWire.reply.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixVerdictWire_kind:alphabet RadixVerdictWire.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixVerdictWire_phase:alphabet RadixVerdictWire.phase.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixVerdictExecute_label (b:nat):alphabet (RadixVerdictExecute.label b).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixChoicePorts_kind:alphabet RadixChoicePorts.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixChoicePorts_data:alphabet RadixChoicePorts.data.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixChoicePorts_cmd:alphabet RadixChoicePorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixChoicePorts_label:alphabet RadixChoicePorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixChoiceLookup_cmd:alphabet RadixChoiceLookup.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixChoiceLookup_label:alphabet RadixChoiceLookup.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixResolvePorts_request:alphabet RadixResolvePorts.request.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixResolvePorts_output:alphabet RadixResolvePorts.output.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixResolvePorts_alphabet:alphabet RadixResolvePorts.alphabet.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixResolvePorts_cmd:alphabet RadixResolvePorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixResolvePorts_label:alphabet RadixResolvePorts.label.
Proof. finite_catalog. Defined.

#[export] Instance port_union {S T:Set} `{alphabet S} `{alphabet T} :
 alphabet (@RadixPortUnion.label S T).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixIndexSocket_cmd:alphabet RadixIndexSocket.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixIndexHost_label (b:nat):alphabet (RadixIndexHost.label b).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixFinalPorts_cmd:alphabet RadixFinalPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPositiveErase_op:alphabet RadixPositiveErase.op.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixFinalPorts_label (b:nat):alphabet (RadixFinalPorts.label b).
Proof. finite_catalog. Defined.

(** The sole index is the fixed serial-width multiplier. Neither the file
    length nor any integer carried by the input occurs in this inventory. *)
Definition labels b:=@RadixFiniteCatalog.labels _ (inv_RadixFinalPorts_label b).
Theorem finite_signature b x:List.In x(labels b).
Proof. apply RadixFiniteCatalog.listed. Qed.
Definition equal b:=@RadixFiniteCatalog.compare _ (inv_RadixFinalPorts_label b).
Print Assumptions finite_signature.
Print Assumptions equal.
