(** Dependent substitution at an original application, using the physical
    variable split at every cut and the measured product of its operator. *)
From ManuscriptFullCutRoot Require Formation.
From ManuscriptPhysicalCutWalk Require Walk.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptFullCutApplication Require Product.

Definition worker : Formation.worker ManuscriptFullCutObserver.Tables.X :=
  fun G e v s => ManuscriptPhysicalCutWalk.Walk.run G true e v s.

Definition from_tree G t tags a p q g lo hi W R V H z arg body i out j dd n :=
  Product.from_tree G t tags a p q g lo hi W R V H z arg body i out j dd n worker.

Definition measured G W R V H Q S b cap q d D A ds u B g U K extra c h y n full marks b0 bm :=
  Formation.run G ManuscriptFullCutObserver.Tables.X W R V H Q S b cap q d D A ds u B g U K extra
    c h y n full marks b0 bm worker.

Print Assumptions worker.
Print Assumptions from_tree.
Print Assumptions measured.
