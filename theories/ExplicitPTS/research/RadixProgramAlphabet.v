From PTSrk.ExplicitPTS.research Require RadixFinalPorts.
From PTSrk.ExplicitPTS.research Require Export RadixSourceAlphabet.

#[export] Instance inv_RadixRAMTrie_label:alphabet RadixRAMTrie.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPositionPorts_kind:alphabet RadixPositionPorts.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPositionPorts_cmd:alphabet RadixPositionPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPositionPorts_label:alphabet RadixPositionPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPoolCollect_cmd:alphabet RadixPoolCollect.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPoolHost_ctrl:alphabet RadixPoolHost.ctrl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPoolHost_label:alphabet RadixPoolHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOperandWidth_cmd:alphabet RadixOperandWidth.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPoolWidth_label:alphabet RadixPoolWidth.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_NetWords_control:alphabet NetWords.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_NetBits_state:alphabet NetBits.state.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPoolSerial_host:alphabet RadixPoolSerial.host.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceMath_kind:alphabet RadixSliceMath.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceMath_cmd:alphabet RadixSliceMath.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceMath_label:alphabet RadixSliceMath.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceRows_cmd:alphabet RadixSliceRows.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceRows_label:alphabet RadixSliceRows.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceHost_cmd:alphabet RadixSliceHost.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSliceHost_label:alphabet RadixSliceHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixMoveTrie_label:alphabet RadixMoveTrie.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixGroupCollect_cmd:alphabet RadixGroupCollect.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixGroupCollect_label:alphabet RadixGroupCollect.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixPorts_symbol:alphabet RadixPorts.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixViewArithmetic_op:alphabet RadixViewArithmetic.op.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixViewArithmetic_cmd:alphabet RadixViewArithmetic.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixViewArithmetic_label:alphabet RadixViewArithmetic.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixViewPieces_cmd:alphabet RadixViewPieces.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixViewPieces_label:alphabet RadixViewPieces.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBundleHost_cmd:alphabet RadixBundleHost.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixBundleHost_label:alphabet RadixBundleHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixForestPorts_cmd:alphabet RadixForestPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixForestPorts_label:alphabet RadixForestPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixCapacity_label:alphabet RadixCapacity.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixAtlasPorts_cmd:alphabet RadixAtlasPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixAtlasPorts_label:alphabet RadixAtlasPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSerialCatalogPorts_label:alphabet RadixSerialCatalogPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixMasterFeed_destination:alphabet RadixMasterFeed.destination.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixSerialGauge_label (b:nat):alphabet (RadixSerialGauge.label b).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixAtlasWidth_cmd:alphabet RadixAtlasWidth.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixMasterFeed_cmd:alphabet RadixMasterFeed.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixMasterFeed_label (b:nat):alphabet (RadixMasterFeed.label b).
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRankPorts_mode:alphabet RadixRankPorts.mode.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRankPorts_frame:alphabet RadixRankPorts.frame.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRankPorts_symbol:alphabet RadixRankPorts.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixAdjacentPorts_symbol:alphabet RadixAdjacentPorts.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixReplyMachine_field:alphabet RadixReplyMachine.field.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixReplyMachine_direction:alphabet RadixReplyMachine.direction.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixReplyPorts_control:alphabet RadixReplyPorts.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterPairPorts_cmd:alphabet RadixScatterPairPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNext_cmd:alphabet RadixScatterNext.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixGatherSeedPorts_cmd:alphabet RadixGatherSeedPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixDriveRules_control:alphabet RadixDriveRules.control.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixGatherDirectoryPorts_cmd:alphabet RadixGatherDirectoryPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixVerdictPorts_cmd:alphabet RadixVerdictPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixLoadRules_cmd:alphabet RadixLoadRules.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixLevelHost_symbol:alphabet RadixLevelHost.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAffine_fixed_bits:alphabet RadixScatterNextAffine.fixed_bits.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAffine_flags:alphabet RadixScatterNextAffine.flags.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextAffinePorts_cmd:alphabet RadixScatterNextAffinePorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPiecePairs_cmd:alphabet RadixScatterNextPiecePairs.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPieceHost_symbol:alphabet RadixScatterNextPieceHost.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextShared_data:alphabet RadixScatterNextShared.data.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPrefixPorts_cmd:alphabet RadixScatterNextPrefixPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextPrefixPorts_symbol:alphabet RadixScatterNextPrefixPorts.symbol.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextSeamPorts_flags:alphabet RadixScatterNextSeamPorts.flags.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixScatterNextSeamPorts_command:alphabet RadixScatterNextSeamPorts.command.
Proof. finite_catalog. Defined.
