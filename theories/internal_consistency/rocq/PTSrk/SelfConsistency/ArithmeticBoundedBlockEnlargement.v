(** A bounded existential block can use a larger common witness bound while
    retaining its literal matrix. This is an internal arithmetic deduction. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticBoundedQuantifierBlocks.
Module ArithmeticBoundedBlockEnlargement.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticDomainDeductions.ArithmeticDomainDeductions ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Definition widen k : forall G V W A,derives G (Le V W)->
 derives G (exists_block k V A)->derives G (exists_block k W A).
Proof.
 induction k as [|k IH];intros G V W A HV HA;cbn [exists_block] in *;[exact HA|].
 pose proof (renaming _ _ Datatypes.S HV) as PH;cbn [rename_formula] in PH.
 eapply ex_elim;[exact HA|];apply fresh_exists,and_intro.
 - eapply transitive;[eapply and_left;apply here|apply under;exact PH].
 - eapply IH;[apply under;exact PH|eapply and_right;apply here].
Defined.
End ArithmeticBoundedBlockEnlargement.
Print Assumptions ArithmeticBoundedBlockEnlargement.widen.
