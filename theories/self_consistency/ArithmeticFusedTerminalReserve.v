(** The strict original application premises can pay for the next binder grade
    and one extra insertion together, before the argument is captured. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticAdditionOrder ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticAdditionCancellation
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticTypingRowDescent ArithmeticFusedBinderAllowance ArithmeticFusedGradedLookup ArithmeticFusedPathBudget
 ArithmeticFusedFutureFamilyContext ArithmeticFusedFutureFrameEntries ArithmeticFusedFutureFamilyBinder
 ArithmeticFusedFutureSourceMemory ArithmeticFusedApplicationRange ArithmeticFusedSourceRange
 ArithmeticFusedMemorySource ArithmeticFusedMemoryPremise ArithmeticFusedTerminalNamedSlot
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFusedFutureWindow
 ArithmeticFusedFutureGuardedFrame ArithmeticFusedFutureGuardedWorld ArithmeticFusedResidualObservation
 ArithmeticFusedInsertionPaths ArithmeticFusedEnvironmentWidth ArithmeticWorkerConstructionSetup.
Module ArithmeticFusedTerminalReserve.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module M:=ArithmeticFusedMemorySource.ArithmeticFusedMemorySource.
Module P:=ArithmeticFusedMemoryPremise.ArithmeticFusedMemoryPremise.
Module C:=ArithmeticFusedFutureFamilyContext.ArithmeticFusedFutureFamilyContext.
Module R:=ArithmeticTypingRowDescent.ArithmeticTypingRowDescent.
Module S0:=ArithmeticFusedSourceRange.ArithmeticFusedSourceRange.
Module L:=ArithmeticFusedGradedLookup.ArithmeticFusedGradedLookup.
Local Abbreviation family:=ArithmeticFusedApplicationRange.family.
Local Abbreviation one:=(Succ Zero).
Local Abbreviation row O Lt k D t A:=(ArithmeticCheckerFacts.fact Lt (R.carrier O)
 (ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [k;D;t;A]).
Local Abbreviation app:=(binary TApp).
Definition promote G q seed g n D (state:derives G (L.state q seed g n D)):
 derives G (L.state q seed (Succ g) n D).
Proof. apply and_intro;[|eapply and_right;exact state].
 eapply transitive;[eapply and_left;exact state|].
 apply ArithmeticFusedBinderAllowance.cap_monotone,successor_right,reflexive.
Defined.
Local Abbreviation K s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation at_window s v h:=(ArithmeticFusedFutureGuardedFrame.worlds s (ArithmeticFusedFutureWindow.narrow v h Zero)).
Local Abbreviation rr s v t u:=(ArithmeticTypedEnvironmentSyntax.replaced (K s) one (depth v) (env v) t u).
Local Abbreviation validity s v seed h g u V:=(ArithmeticFusedResidualObservation.validity (at_window s v h) seed g
 (ArithmeticFusedInsertionPaths.node Zero (depth v) (ArithmeticFusedFutureFrameEntries.context v) u V)).
Definition named G O s v h seed g f B u A y V (mk:derives G (ArithmeticHereditaryNormalSetup.conditions (K s)))
 (subj:derives G (rr s v u y)) (class:derives G (rr s v A V))
 (pair:derives G (P.answer O s v h seed g f B u A)):derives G (validity s v seed h g y V).
Proof.
 pose (cap:=ArithmeticFusedApplicationRange.capacity s).
 pose proof (push 1 cap G _ mk) as mm;unfold raise in mm;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in mm.
 pose proof (push 1 cap G _ subj) as ss;unfold raise in ss;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in ss.
 pose proof (push 1 cap G _ class) as cc;unfold raise in cc;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in cc.
 eapply (eliminate 1 cap);[|exact pair]. unfold raise;rewrite ArithmeticFusedResidualObservation.validity_ren,ArithmeticFusedInsertionPaths.node_ren,
 ArithmeticFusedFutureGuardedFrame.worlds_ren,ArithmeticFusedFutureWindow.narrow_ren.
 pose (ns:=move_setup Datatypes.S s). pose (nv:=ArithmeticFusedFutureWindow.narrow (move_frame Datatypes.S v) (shift_term h) (Var 0)).
match goal with |-derives ?H _=>change (derives H (ArithmeticFusedResidualObservation.validity (ArithmeticFusedFutureGuardedFrame.worlds ns nv)
    (shift_term seed) (shift_term g) (ArithmeticFusedInsertionPaths.node Zero (depth nv) (ArithmeticFusedFutureFrameEntries.context nv) (shift_term y) (shift_term V)))) end.
 eapply (ArithmeticFusedTerminalNamedSlot.named _ (ArithmeticHereditaryNormalSetup.rename_parameters Datatypes.S O)
    (source ns) (tick nv) (local ns nv) _ (ArithmeticFusedEnvironmentWidth.limit (bound ns)) _ _ (shift_term u) (shift_term A));
 [apply under;exact mm|apply under;exact ss|apply under;exact cc|do 2 eapply and_right;apply here].
Defined.
Section Original.
Context (G:list formula) (O:ArithmeticHereditaryNormalSetup.parameters) (s:setup) (v:frame) (w Z seed g M0 j T Lt e f B u A:term)
 (ready:C.ready G s v w Z)
 (ih:derives G (M.rows false (family s v w Z) (M.Retained seed O) M0 (remaining v) j))
 (rows:derives G (R.state (origin s) j T Lt))
 (bt:derives G (Le T (R.pool_limit (origin s)))) (bl:derives G (Le Lt (R.pool_limit (origin s))))
 (function:derives G (row (origin s) Lt (arity v) (domain v) f B))
 (argument:derives G (row (origin s) Lt (arity v) (domain v) u A))
 (reach:derives G (Le (S0.reserve e M0 (Succ j)) (remaining v)))
 (grade:derives G (Le (Add g (Succ j)) (R.carrier (origin s))))
 (root:derives G (L.state (target s) seed g (depth v) (ArithmeticFusedFutureFrameEntries.context v)))
 (memory:derives G (ArithmeticFusedFutureSourceMemory.memory O s v))
 (nf:derives G (ArithmeticFusedFutureFamilyBinder.normal s (arity v) (app f u))).
Definition operands:derives G (P.answer O s v (Succ e) seed (Succ g) f B u A).
Proof.
 assert (extent:derives G (Le one (Succ M0))) by (apply ArithmeticSuccessorDeductions.successor_monotone,zero).
 assert (plus:derives G (Eq (Add one e) (Succ e))).
 { eapply ArithmeticEquality.transitivity;[apply ArithmeticSuccessorDeductions.left_successor|apply ArithmeticEquality.successor,ArithmeticAdditionOrder.left_zero]. }
 assert (paid:derives G (Le (S0.reserve (Succ e) M0 j) (remaining v))).
 { eapply left_equality with (s:=S0.reserve (Add one e) M0 j);[apply ArithmeticEquality.addition;[exact plus|apply eq_reflexivity]|].
   eapply transitive;[exact (S0.debit G e M0 j one extent)|exact reach]. }
 pose proof (ArithmeticFusedPathBudget.descend G g j _ grade) as next.
 eapply P.select_window;[exact ready| | | |exact (promote _ _ _ _ _ _ root)|exact memory|exact nf].
 - eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|exact paid].
 - exact (M.child_within G (family s v w Z) (M.Retained seed O) M0 (remaining v) j T Lt (Succ e) (Succ g)
        (arity v) (domain v) f B ih rows bt bl function paid next).
 - exact (M.child_within G (family s v w Z) (M.Retained seed O) M0 (remaining v) j T Lt (Succ e) (Succ g)
        (arity v) (domain v) u A ih rows bt bl argument paid next).
Defined.
Definition argument_slot y V (subj:derives G (rr s v u y)) (class:derives G (rr s v A V)):
 derives G (validity s v seed (Succ e) (Succ g) y V).
Proof. eapply named;[eapply ArithmeticWorkerConstructionSetup.source_conditions;
 exact (and_left _ _ _ (and_right _ _ _ (C.facts ready C.Funding)))|exact subj|exact class|exact operands]. Defined.
End Original.
End ArithmeticFusedTerminalReserve.
Print Assumptions ArithmeticFusedTerminalReserve.argument_slot.
