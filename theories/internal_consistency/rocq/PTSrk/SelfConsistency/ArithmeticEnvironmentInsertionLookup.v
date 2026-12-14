(** Complete bounded numeric-index induction for lookup through insertion. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticDomainDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftConstruction ArithmeticInsertionLookupSyntax ArithmeticInsertionLookupCases ArithmeticEnvironmentInsertionProgram.
Module ArithmeticEnvironmentInsertionLookup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticClauseAssignments ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryProgram.ArithmeticHereditaryProgram ArithmeticHereditaryFacts.ArithmeticHereditaryFacts ArithmeticEnvironmentLookupShiftConstruction.ArithmeticEnvironmentLookupShiftConstruction ArithmeticInsertionLookupSyntax.ArithmeticInsertionLookupSyntax ArithmeticInsertionLookupCases.ArithmeticInsertionLookupCases.
Definition point_zero G W R d T V I Y U k E F u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (HC:derives G (Le (limit W) Y))
  (BK:derives G (Le k W)) (BF:derives G (Le F W))
  (HI:derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ V) k E F))
  (HG:derives G (get T (Succ W) E Zero u)) : derives G (result Y U k F Zero u).
Proof.
  eapply ArithmeticEnvironmentInsertionProgram.cases;[|exact MI|exact HI].
  split;[exact (base_branch G W R d T V I Y U k E F Zero u MT MU HC BF HG)|].
  split;[exact (zero_branch G W R d T V I Y U k E F u MT MU HC BF HG)|exact tt].
Defined.
Definition point_successor G W R d T V I Y U k E F i u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (HC:derives G (Le (limit W) Y))
  (HP:derives G (at_code W T V I Y U i))
  (BK:derives G (Le k W)) (BF:derives G (Le F W))
  (HI:derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ V) k E F))
  (HG:derives G (get T (Succ W) E (Succ i) u)) : derives G (result Y U k F (Succ i) u).
Proof.
  eapply ArithmeticEnvironmentInsertionProgram.cases;[|exact MI|exact HI].
  split;[exact (base_branch G W R d T V I Y U k E F (Succ i) u MT MU HC BF HG)|].
  split;[exact (successor_branch G W R d T V I Y U k E F i u MT MU HC BF BK HP HG)|exact tt].
Defined.
Definition at_zero G W R d T V I Y U
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (HC:derives G (Le (limit W) Y)) : derives G (at_code W T V I Y U Zero).
Proof.
  pose proof (push 4 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 4 W G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 4 W G _ MI) as PI;unfold raise in PI;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PI.
  pose proof (push 4 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_zero;[relax PT|relax PU|relax PI|relax PC| | |apply under,here|apply here].
  - apply under,under;exact (variable_bound 4 W G 3 ltac:(lia)).
  - apply under,under;exact (variable_bound 4 W G 1 ltac:(lia)).
Defined.
Definition at_successor G W R d T V I Y U i
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (HC:derives G (Le (limit W) Y)) (HP:derives G (at_code W T V I Y U i)) : derives G (at_code W T V I Y U (Succ i)).
Proof.
  pose proof (push 4 W G _ MT) as PT;unfold raise in PT;rewrite model_rename in PT.
  pose proof (push 4 W G _ MU) as PU;unfold raise in PU;rewrite model_rename in PU.
  pose proof (push 4 W G _ MI) as PI;unfold raise in PI;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PI.
  pose proof (push 4 W G _ HC) as PC;unfold raise in PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  pose proof (push 4 W G _ HP) as PP;unfold raise in PP;rewrite at_rename in PP.
  apply ArithmeticBoundedQuantifierBlocks.introduce;apply imp_intro,imp_intro.
  eapply point_successor;[relax PT|relax PU|relax PI|relax PC|relax PP| | |apply under,here|apply here].
  - apply under,under;exact (variable_bound 4 W G 3 ltac:(lia)).
  - apply under,under;exact (variable_bound 4 W G 1 ltac:(lia)).
Defined.
Definition all_transport G W R d T V I Y U
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (HC:derives G (Le (limit W) Y)) : derives G (All (property W T V I Y U)).
Proof.
  apply induct;[apply at_bounded|rewrite property_inst;eapply at_zero;[exact MT|exact MU|exact MI|exact HC]|].
  pose proof (renaming _ _ S MT) as PT;rewrite model_rename in PT.
  pose proof (renaming _ _ S MU) as PU;rewrite model_rename in PU.
  pose proof (renaming _ _ S MI) as PI;rewrite ArithmeticEnvironmentInsertionProgram.model_rename in PI.
  pose proof (renaming _ _ S HC) as PC;cbn [rename_formula] in PC;rewrite limit_rename in PC.
  apply all_intro,imp_intro;unfold property;rewrite at_subst,!next_shift;cbn [subst_term next_subst].
  eapply at_successor;[relax PT|relax PU|relax PI|relax PC|apply here].
Defined.
Definition lookup_transport G W R d T V I Y U k E F i u
  (MT:derives G (model W R d T (Succ W))) (MU:derives G (model Y R d U (Succ Y)))
  (MI:derives G (ArithmeticEnvironmentInsertionProgram.model V I (Succ V)))
  (HC:derives G (Le (limit W) Y))
  (BK:derives G (Le k W)) (BF:derives G (Le F W))
  (HI:derives G (ArithmeticEnvironmentInsertionProgram.fact I (Succ V) k E F))
  (HG:derives G (get T (Succ W) E i u)) : derives G (result Y U k F i u).
Proof.
  pose proof (all_elim G _ i (all_transport G W R d T V I Y U MT MU MI HC)) as HP;rewrite property_inst in HP.
  exact (use_at G W T V I Y U i k E F u HP BK BF HI HG).
Defined.
End ArithmeticEnvironmentInsertionLookup.
Print Assumptions ArithmeticEnvironmentInsertionLookup.all_transport.
Print Assumptions ArithmeticEnvironmentInsertionLookup.lookup_transport.
