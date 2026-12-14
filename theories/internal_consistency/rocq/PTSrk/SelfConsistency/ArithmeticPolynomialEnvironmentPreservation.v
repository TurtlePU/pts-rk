(** Scope preservation for a supplied actual EnvShift. Construction and
    functionality identify its output; both facts remain in the same worker. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticFormulaActions ArithmeticDomainDeductions ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticHereditaryProgram ArithmeticHereditaryFacts
 ArithmeticHereditaryConstructors ArithmeticEnvironmentShiftFunctionality ArithmeticFixedPolynomialEnvironmentShift
 ArithmeticPolynomialEnvironmentSyntax ArithmeticLiftedEnvironmentSyntax ArithmeticNumericConstructors ArithmeticScopeConstructors.
Module ArithmeticPolynomialEnvironmentPreservation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticSuccessorDeductions.ArithmeticSuccessorDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticDomainDeductions.ArithmeticDomainDeductions
 ArithmeticCallSyntax.ArithmeticCallSyntax ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticFactTransport.ArithmeticFactTransport
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticHereditaryProgram.ArithmeticHereditaryProgram
 ArithmeticFixedPolynomialEnvironmentShift.ArithmeticFixedPolynomialEnvironmentShift.
Definition shifted_scope G B R W T n k E F
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CS:derives G (Le (original_capacity n k E) B))
 (CW:derives G (Le (worker_capacity n k E) W))
 (SE:derives G (fact T (Succ W) (slot EnvScope) [n;k;E]))
 (HF:derives G (fact T (Succ W) (slot EnvShift) [E;F])) :
 derives G (fact T (Succ W) (slot EnvScope) [Succ n;k;F]).
Proof.
 pose proof (construct G B R W T n k E MR MW CS CW SE) as HC.
 pose proof (renaming _ _ S MR) as PR;rewrite model_rename in PR.
 pose proof (renaming _ _ S MW) as PW;rewrite ArithmeticHereditaryFacts.model_rename in PW.
 pose proof (renaming _ _ S HF) as PF;rewrite fact_rename in PF;cbn [map rename_term] in PF.
 eapply ex_elim;[exact HC|];unfold shift_formula;rewrite fact_rename;cbn [map rename_term].
 match goal with |-derives ?C _=>
 assert (EQ:derives C (Eq (Var 0) (shift_term F))) by
 (eapply ArithmeticEnvironmentShiftFunctionality.shift_unique;
 [relax PR|relax PW|eapply and_left;eapply and_right;apply here|relax PF]) end.
 eapply transport;[|eapply and_right;eapply and_right;apply here].
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact EQ|exact tt]]].
Defined.
Definition lifted_scope G B R W T n k F
 (MR:derives G (model B R (Succ B)))
 (MW:derives G (ArithmeticHereditaryFacts.model W R (Succ B) T (Succ W)))
 (CZ:derives G (Le (invoke Natural [Zero;Zero]) B))
 (CV:derives G (Le (invoke Scope [Succ n;unary TVar (nc 0)]) B))
 (CH:derives G (Le (query EnvScope [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted F]) W))
 (SF:derives G (fact T (Succ W) (slot EnvScope) [Succ n;k;F])) :
 derives G (fact T (Succ W) (slot EnvScope) [Succ n;Succ k;ArithmeticLiftedEnvironmentSyntax.lifted F]).
Proof.
 eapply ArithmeticHereditaryConstructors.scope_extension;[exact MW|exact SF| |exact CH].
 eapply (ArithmeticScopeConstructors.leaf _ true _ _ _ _ Zero);
 [exact MR|apply ArithmeticNumericConstructors.zero;[exact MR|exact CZ]|apply successor_monotone,zero|exact CV].
Defined.
End ArithmeticPolynomialEnvironmentPreservation.
Print Assumptions ArithmeticPolynomialEnvironmentPreservation.shifted_scope.
Print Assumptions ArithmeticPolynomialEnvironmentPreservation.lifted_scope.
