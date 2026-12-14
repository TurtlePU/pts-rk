(** Identify the witnesses returned by bounded binder computation from its
    actual child calls.  Functionality supplies equality, without requiring
    a second constructor call or a larger output bound. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryProgram
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticSupportedLiftResult ArithmeticLiftedEnvironmentSyntax
 ArithmeticHereditaryFunctionSetup ArithmeticHereditaryFunctionSyntax ArithmeticHereditaryFunctionInvariant
 ArithmeticHereditaryFunctionality ArithmeticHereditaryFunctionBinder ArithmeticFusedBinderAssembly.
Module ArithmeticFusedBinderOutputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation worker:=ArithmeticFusedBinderAssembly.worker.
Definition determined G N r n E t u (model:derives G (conditions N)) (computed:derives G (replaced N r n E t u)):
 derives G (ArithmeticHereditaryFunctionSyntax.replace_result (worker N) r n E t u).
Proof.
 pose proof (ArithmeticHereditaryFunctionality.property_of G (worker N) ArithmeticHereditaryProgram.Replace
  [r;n;E;t;u] (ArithmeticFusedBinderAssembly.functional _ _ model) computed) as h.
 rewrite ArithmeticHereditaryFunctionSyntax.property_inst in h.
 exact (ArithmeticHereditaryFunctionInvariant.replace_extract G (worker N) (worker_table N) r n E t u
  (and_left _ _ _ h) computed).
Defined.
Definition binder G N lam r n E A b Y Z H0 u (model:derives G (conditions N))
 (domain:derives G (replaced N r n E A Y))
 (shift:derives G (ArithmeticSupportedLiftResult.shifted N E H0))
 (body:derives G (replaced N r (Succ n) (ArithmeticLiftedEnvironmentSyntax.lifted H0) b Z))
 (output:derives G (replaced N r n E (binary (ArithmeticHereditaryFunctionBinder.binder_tag lam) A b) u)):
 derives G (Eq (binary (ArithmeticHereditaryFunctionBinder.binder_tag lam) Y Z) u).
Proof.
 exact (ArithmeticHereditaryFunctionBinder.binder_value G (worker N) lam r n E A b Y Z H0 u
  (ArithmeticFusedBinderAssembly.functional _ _ model) (determined _ _ _ _ _ _ _ model domain)
  shift (determined _ _ _ _ _ _ _ model body) output).
Defined.
End ArithmeticFusedBinderOutputs.
Print Assumptions ArithmeticFusedBinderOutputs.binder.
