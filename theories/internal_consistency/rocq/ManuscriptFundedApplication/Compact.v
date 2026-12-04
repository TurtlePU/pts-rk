(** Recover exactly the image already stored in the frame, in a table whose
    width depends only on the two small scopes. This also pays its output. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticCallArguments
 ArithmeticExistingRawSubstitution ArithmeticRawSubstitutionModelSyntax ArithmeticSubstitutionModelRecovery.
From ManuscriptErasureSubstitute Require RawAnswer RawWrites.
From ManuscriptArithmeticPass Require Workspace.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Theorem visible G C S b H Q R n k z x y
 (small:derives G(model C S(Succ C)))(compact:derives G(model b H(Succ b)))(actual:derives G(model Q R(Succ Q)))
 (fee:derives G(Le(ArithmeticRawSubstitutionModelSyntax.target C)b))(index:derives G(Le k n))
 (operand:derives G(row C S Scope[n;z]))(old:derives G(row C S Scope[Succ n;x]))
 (image:derives G(row Q R Substitute[k;z;x;y])):derives G(row b H Substitute[k;z;x;y]).
Proof.
 pose(graph:=ArithmeticExistingRawSubstitution.construct G C S b H n k z x small compact fee operand old index).
 eapply(RawAnswer.with_output _ _ _ _ _ _ _ graph);intros J f v m bound new.
 pose proof(m _ actual)as M;pose proof(m _ compact)as N;rewrite model_rename in M,N.
 pose proof(m _ image)as given;rewrite fact_rename in given;cbn[map]in given.
 pose(unique:=ArithmeticSubstitutionModelRecovery.cross_unique _ _ _ _ _ _ _ _ _ _ N M new given).
 rewrite fact_rename;eapply ArithmeticCallArguments.four_equal;
 [apply eq_reflexivity|apply eq_reflexivity|apply eq_reflexivity|exact unique|exact new].
Qed.
Definition output_bound G Q R k z x y (image:derives G(row Q R Substitute[k;z;x;y])):derives G(Le y Q):=
 Workspace.field _ _ _ _ _ 3 image.
Print Assumptions visible.
