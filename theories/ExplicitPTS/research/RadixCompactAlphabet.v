From PTSrk.ExplicitPTS.research Require Export RadixCompactLowerAlphabet.
From PTSrk.ExplicitPTS.research Require RadixCompactMachine.
#[export] Instance inv_compact_handoff_ctl:alphabet RadixCompactHandoffPorts.local. Proof. finite_catalog. Defined.
#[export] Instance inv_compact_handoff {A:Set} `{alphabet A}:alphabet(@RadixCompactHandoffHost.inner A). Proof. finite_catalog. Defined.
#[export] Instance compact b:alphabet(RadixCompactMachine.label b).
Proof. unfold RadixCompactMachine.label,RadixCompactHandoffHost.label,RadixCompactMachine.core,RadixCompactBase.label,RadixCompactCommon.label,RadixCompactHost.label,RadixRAMTreeJobUnion.label,RadixRAMTreeUnion.lab;typeclasses eauto 24. Defined.
Theorem covers_compact b t:List.In t(@RadixFiniteCatalog.labels(RadixCompactMachine.label b)_). Proof. apply RadixFiniteCatalog.listed. Qed.
Print Assumptions covers_compact.
