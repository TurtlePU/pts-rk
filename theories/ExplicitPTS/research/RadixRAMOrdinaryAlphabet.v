From PTSrk.ExplicitPTS.research Require Export RadixRAMAlphabet.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeBridge RadixRAMTreeSerial RadixOrdinaryJobHost.

#[export] Instance inv_pool_sum {A B:Set} `{alphabet A} `{alphabet B}:alphabet(RadixPoolMerge.label A B). Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryPorts_cmd:alphabet RadixOrdinaryPorts.cmd.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryHost_ctrl:alphabet RadixOrdinaryHost.ctrl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryHost_label:alphabet RadixOrdinaryHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryCompare_ctl:alphabet RadixOrdinaryCompare.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryFinalHost_label:alphabet RadixOrdinaryFinalHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryRawPorts_style:alphabet RadixOrdinaryRawPorts.style.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryRawPorts_kind:alphabet RadixOrdinaryRawPorts.kind.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryRawPorts_ctl:alphabet RadixOrdinaryRawPorts.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryRawPorts_label:alphabet RadixOrdinaryRawPorts.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryRawHost_label:alphabet RadixOrdinaryRawHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryMaterial_form:alphabet RadixOrdinaryMaterial.form.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryMaterial_ctrl:alphabet RadixOrdinaryMaterial.ctrl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryMaterial_label:alphabet RadixOrdinaryMaterial.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryReduce_ctrl:alphabet RadixOrdinaryReduce.ctrl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryReduce_label:alphabet RadixOrdinaryReduce.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryPoint_ctl:alphabet RadixOrdinaryPoint.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryPoint_label:alphabet RadixOrdinaryPoint.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryExpr_ctl:alphabet RadixOrdinaryExpr.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryExpr_label:alphabet RadixOrdinaryExpr.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryStage_ctl:alphabet RadixOrdinaryStage.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryStage_label:alphabet RadixOrdinaryStage.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryDecide_ctl:alphabet RadixOrdinaryDecide.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryDecide_label:alphabet RadixOrdinaryDecide.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryJobHost_ctl:alphabet RadixOrdinaryJobHost.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixOrdinaryJobHost_label:alphabet RadixOrdinaryJobHost.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRAMTreeWidth_label:alphabet RadixRAMTreeWidth.label.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRAMTreeSerial_host:alphabet RadixRAMTreeSerial.host.
Proof. finite_catalog. Defined.

#[export] Instance inv_RadixRAMTreeRecode_ctl:alphabet RadixRAMTreeRecode.ctl.
Proof. finite_catalog. Defined.

#[export] Instance inv_tree_bridge {T:Set} `{alphabet T}:alphabet(@RadixRAMTreeBridge.label T). Proof. finite_catalog. Defined.
