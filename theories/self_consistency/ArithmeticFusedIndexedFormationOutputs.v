(** Name only the two fields of an accepted original binder output. The
    supplied computation itself yields the equation and the named replay. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes ArithmeticHereditaryProgram ArithmeticHereditaryInversion
 ArithmeticHereditaryFunctionBinder ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedSlots.
Module ArithmeticFusedIndexedFormationOutputs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module V:=ArithmeticFusedZeroFrameWitnesses.ArithmeticFusedZeroFrameWitnesses.
Module HP:=ArithmeticHereditaryProgram.ArithmeticHereditaryProgram.
Local Abbreviation rn:=rename_term. Local Abbreviation tag:=ArithmeticHereditaryFunctionBinder.binder_tag.
Definition split G K lam r n E a t u Goal (m:derives G (conditions K)) (run:derives G (replaced K r n E (binary (tag lam) a t) u))
 (next:forall J f,V.move G J f->forall X Z,derives J (Eq (binary (tag lam) X Z) (rn f u))->
 derives J (replaced (rename_parameters f K) (rn f r) (rn f n) (rn f E) (binary (tag lam) (rn f a) (rn f t)) (binary (tag lam) X Z))->
 derives J (rename_formula f Goal)):derives G Goal.
Proof.
 pose (W:=worker_bound K). pose (R:=syntax_table K). pose (d:=Succ (syntax_bound K)). pose (H:=worker_table K).
 pose proof (ArithmeticHereditaryInversion.replace_invert G (tag lam) W R d H (Succ W) r n E (ArithmeticTreeCodes.pair_term a t) u (worker_model _ _ m) run) as h.
 rewrite ArithmeticHereditaryFunctionBinder.binder_cases in h;eapply ArithmeticRelativeHornCases.run;[|exact h];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise.
 pose (f:=fun j:nat=>8+j). match goal with |-derives (?F0::?J) _=>pose proof (V.raised 8 W G F0) as mv;
 pose proof (ArithmeticRelativeHornArguments.argument (F0::J) (HP.replace_binder (tag lam)) R d H (Succ W) (HP.slot HP.Replace)
 [Var 0;Var 1;Var 2;binary (tag lam) (Var 3) (Var 4);binary (tag lam) (Var 5) (Var 6)] [r;n;E;binary (tag lam) a t;u] 4 eq_refl (here J F0)) as eq end.
 rewrite ArithmeticHereditaryFunctionBinder.binder_size in eq;cbn [nth] in eq.
 match type of eq with derives ?J _=>change (derives J (Eq (binary (tag lam) (Var 5) (Var 6)) (rn f u))) in eq end.
 eapply (next _ f mv (Var 5) (Var 6));[exact eq|]. pose proof (mv _ run) as rp;rewrite replaced_rename,ArithmeticBinaryConstructors.binary_rename in rp.
 eapply ArithmeticFactTransport.transport;[|exact rp]. do 4 (split;[apply eq_reflexivity|]);split;[apply symmetry;exact eq|exact tt].
Defined.
End ArithmeticFusedIndexedFormationOutputs.
Print Assumptions ArithmeticFusedIndexedFormationOutputs.split.
