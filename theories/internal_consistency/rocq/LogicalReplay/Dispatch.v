(** Split a real accepted tag before interpreting it. The two remaining
    ports are restricted to the indicated original logical constructors. *)
From Hw Require Syntax Theories.
From ModelQuery Require World.
From HSepAdapter Require Graph.
From SelectedModel Require Certificate.
From Algebraic Require Admission Domain Lines.
From LogicalReplay Require Logical Propositions.
Module T := Hw.Theories.
Definition binding tag := match tag with
 | T.LVacuous _ | T.LInstantiate _ _ => true | _ => false end.
Definition symbol tag := match tag with
 | T.LEqRefl _ | T.LEqEuclid _ _ _ | T.LFn1 _ _ _ | T.LFn2 _ _ _ _ _
 | T.LRel1 _ _ _ | T.LRel2 _ _ _ _ _ | T.LRel3 _ _ _ _ _ _ _ => true | _ => false end.
Definition cases w selects := forall tag p, selects tag=true ->
 T.axiom_formula T.THFinite tag=Some p -> Lines.valid w p.

Theorem assemble w (bind:cases w binding)(atomic:cases w symbol) tag p
 (logic:Logical.user tag=false)(ok:T.axiom_formula T.THFinite tag=Some p):Lines.valid w p.
Proof.
 destruct tag;try discriminate.
 all: try solve[lazymatch type of ok with T.axiom_formula _ ?t=Some ?q=>
   first[exact(bind t q eq_refl ok)|exact(atomic t q eq_refl ok)] end].
 all: unfold T.axiom_formula in ok;cbn [T.raw_axiom T.is_ea T.is_h T.is_hfinite andb T.guard] in ok;
 try discriminate;apply T.guard_some in ok as [_ <-].
 - apply Propositions.lk.
 - apply Propositions.ls.
 - apply Propositions.lc.
 - apply Propositions.all_dist.
Qed.

Theorem report_graph {n} G (b:DirectRFirstOrder.FirstOrder.term n) xs (chosen:Admission.report G b xs):
 Graph.valid(Domain.world G xs).
Proof.
 exact(@Graph.from_checked (Domain.world G xs) (Certificate.table xs) eq_refl eq_refl eq_refl (Domain.checked G b xs chosen)).
Qed.
Print Assumptions assemble.
Print Assumptions report_graph.
