From PTSrk.ExplicitPTS.research Require Export RadixRAMOrdinaryAlphabet.
From PTSrk.ExplicitPTS.research Require RadixRAMTreeHost RadixRAMTreeEndpoint.
#[export] Instance full_signature:alphabet RadixRAMTreeHost.label. Proof. unfold RadixRAMTreeHost.label,RadixRAMTreeJobUnion.label,RadixRAMTreeUnion.lab;typeclasses eauto. Defined.
Print Assumptions full_signature.

#[export] Instance inv_tree_endpoint:alphabet RadixRAMTreeEndpoint.label.
Proof. finite_catalog. Defined.

Theorem covers_tree t:List.In t(@RadixFiniteCatalog.labels RadixRAMTreeEndpoint.label _). Proof. apply RadixFiniteCatalog.listed. Qed.
Print Assumptions covers_tree.
