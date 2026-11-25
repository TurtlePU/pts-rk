(** Keep the original observer of a captured closure fixed during descent
    through the main typing table. Only the binder grade and reach vary. *)
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ArithmeticHereditaryNormalSetup
 ArithmeticFusedGradedFamily ArithmeticFusedMemoryFamily ArithmeticFusedStagedSource.
Module ArithmeticFusedMemorySource.
Import ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module Staged:=ArithmeticFusedStagedSource.ArithmeticFusedStagedSource.
Module Memory:=ArithmeticFusedMemoryFamily.ArithmeticFusedMemoryFamily.
Record retained := Retained { seed : term; observer : parameters }.
Definition action f p := Retained (f (seed p)) (map_parameters f (observer p)).
Definition observation : Staged.observation.
Proof.
 refine {| Staged.payload:=retained; Staged.move:=action; Staged.result_schema:=Memory.schema;
   Staged.at_grade:=fun P data g=>Memory.Family (ArithmeticFusedGradedFamily.Family P (seed data) g) (observer data) |}.
 - intros p f h same;unfold action;f_equal;[apply same|apply map_parameters_ext,same].
 - intros [n O] f h;unfold action;cbn [seed observer];rewrite map_parameters_compose;reflexivity.
 - intros [n O];unfold action;cbn [seed observer];rewrite map_parameters_identity;reflexivity.
 - reflexivity.
 - reflexivity.
Defined.
Definition rows := Staged.rows observation.
Definition child_within := Staged.child_within observation.
Definition child := Staged.child observation.
Definition original_typing := Staged.original_typing observation.
End ArithmeticFusedMemorySource.
Print Assumptions ArithmeticFusedMemorySource.child.
Print Assumptions ArithmeticFusedMemorySource.original_typing.
