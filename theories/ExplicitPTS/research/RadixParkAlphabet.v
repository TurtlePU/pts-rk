From PTSrk.ExplicitPTS.research Require RadixParkHost.
From PTSrk.ExplicitPTS.research Require Export RadixFinalAlphabet.
#[export] Instance park_shared:alphabet RadixParkPorts.shared.
Proof. finite_catalog. Defined.
#[export] Instance park_control:alphabet RadixParkPorts.ctrl.
Proof. finite_catalog. Defined.
#[export] Instance park_symbol:alphabet RadixParkPorts.label.
Proof. finite_catalog. Defined.
Definition labels b:=@RadixFiniteCatalog.labels (RadixParkHost.label b) ltac:(typeclasses eauto).
Theorem finite_signature b x:List.In x(labels b).
Proof. apply RadixFiniteCatalog.listed. Qed.
Definition equal b:=@RadixFiniteCatalog.compare (RadixParkHost.label b) ltac:(typeclasses eauto).
Print Assumptions finite_signature.
Print Assumptions equal.
