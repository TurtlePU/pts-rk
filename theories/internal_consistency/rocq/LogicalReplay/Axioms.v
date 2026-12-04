(** All logical axioms of the checked HFinite proof system on the selected
    table, uniformly over open assignments and extensions of its world. *)
From Hw Require Theories.
From HSepAdapter Require Graph.
From Algebraic Require Admission Domain Lines.
From LogicalReplay Require Logical Dispatch.
From LineInstantiate Require Endpoint.
From EqualityLines Require Endpoint.

Theorem symbolic w (graph : Graph.valid w) tag p
  (logic : Logical.user tag = false)
  (accepted : Theories.axiom_formula Theories.THFinite tag = Some p) :
  Lines.valid w p.
Proof.
  refine (Dispatch.assemble w _ _ tag p logic accepted).
  - intros which output active checked. destruct which; try discriminate active.
    all: first [eapply LineInstantiate.Endpoint.vacuous; eassumption
               |eapply LineInstantiate.Endpoint.instantiate; eassumption].
  - intros which output active checked.
    exact (EqualityLines.Endpoint.accepted w which output active checked graph).
Qed.

Theorem from_report {n} G (b : DirectRFirstOrder.FirstOrder.term n) xs
  (chosen : Admission.report G b xs) tag p
  (logic : Logical.user tag = false)
  (accepted : Theories.axiom_formula Theories.THFinite tag = Some p) :
  Lines.valid (Domain.world G xs) p.
Proof. exact (symbolic _ (Dispatch.report_graph G b xs chosen) tag p logic accepted). Qed.

Print Assumptions symbolic.
Print Assumptions from_report.
