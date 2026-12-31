From PTSrk.ExplicitPTS.research Require Export RadixRAMOrdinaryAlphabet RadixParkAlphabet.
From PTSrk.ExplicitPTS.research Require RadixCompactRegister RadixCompactWidthHost RadixCompactRecodeHost RadixCompactRelease.
#[export] Instance inv_pool_emit_item:alphabet RadixPoolEmit.item. Proof. finite_catalog. Defined.
#[export] Instance inv_pool_emit_control:alphabet RadixPoolEmit.control. Proof. finite_catalog. Defined.
#[export] Instance inv_pool_emit_label:alphabet RadixPoolEmit.label. Proof. finite_catalog. Defined.
#[export] Instance inv_pool_pad_cmd:alphabet RadixPoolPad.cmd. Proof. finite_catalog. Defined.
#[export] Instance inv_pool_pad_label:alphabet RadixPoolPad.label. Proof. finite_catalog. Defined.
#[export] Instance inv_compact_domain_ctl:alphabet RadixCompactDomain.ctl. Proof. finite_catalog. Defined.
#[export] Instance inv_compact_domain_label:alphabet RadixCompactDomain.label. Proof. finite_catalog. Defined.
#[export] Instance inv_compact_list_ctl:alphabet RadixCompactListRules.ctl. Proof. finite_catalog. Defined.
#[export] Instance inv_compact_list_port {A:Set} `{alphabet A}:alphabet(@RadixCompactListHost.label A). Proof. finite_catalog. Defined.
#[export] Instance inv_compact_recode_port {A:Set} `{alphabet A}:alphabet(@RadixCompactRecodeHost.label A). Proof. finite_catalog. Defined.
#[export] Instance register {A:Set} `{alphabet A}:alphabet(RadixCompactRegister.label A).
Proof. unfold RadixCompactRegister.label,RadixCompactInstalled.label,RadixCompactPadUnion.label,RadixCompactInstalled.layer,RadixCompactDomainUnion.label;typeclasses eauto 10. Defined.
#[export] Instance compact_width b:alphabet(RadixCompactWidthHost.label b). Proof. unfold RadixCompactWidthHost.label,RadixPoolOverlay.label;typeclasses eauto 10. Defined.
#[export] Instance inv_compact_release_cmd:alphabet RadixCompactRelease.command. Proof. finite_catalog. Defined.
#[export] Instance inv_compact_release b:alphabet(RadixCompactRelease.label b). Proof. finite_catalog. Defined.
Print Assumptions register.
Print Assumptions compact_width.
