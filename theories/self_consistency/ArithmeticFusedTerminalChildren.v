(** Invert the original function slot at the affordable captured frame. Its
    compact declaration replacement has the same classifier as the actual
    function value, including its dependent codomain. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticClauseAssignments ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts
 ArithmeticRelativeHornSyntax ArithmeticHereditaryProgram ArithmeticHereditaryNormalSetup ArithmeticHereditaryFunctionLeaves ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticHereditaryInversion ArithmeticHereditaryFunctionBinder ArithmeticFactTransport
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticTypingFunctionality ArithmeticModelCarrier
 ArithmeticFusedBinderAssembly ArithmeticJointEnvironment ArithmeticSupportedAtomicInterpretation ArithmeticSupportedEnvironmentSyntax
 ArithmeticFusedFutureLeaves ArithmeticFusedZeroFrameWitnesses ArithmeticFusedFutureFrameEntries ArithmeticFusedCapturedIndexCall
 ArithmeticFusedCapturedPrefix ArithmeticFusedCapturedNumerics ArithmeticFusedCapturedSupportedRows ArithmeticFusedFutureFamilyContext
 ArithmeticFusedClosureEnvironment ArithmeticFusedAtomicAppendBudget ArithmeticWorkerConstructionSetup ArithmeticFusedSpineBinder
 ArithmeticFusedFutureLiftedReplay ArithmeticFusedRankOneReplaySyntax ArithmeticFusedComputedArgument ArithmeticFusedFutureTyping
 ArithmeticFusedFutureGuardedBinder ArithmeticFusedFutureCompactChoice ArithmeticFusedCapturedCall ArithmeticTypingOffsetSetup
 ArithmeticSupportedLiftResult ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticTreeCodes ArithmeticTypingOffsetParameters.
Module ArithmeticFusedTerminalChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Local Abbreviation rn:=rename_term.
Local Abbreviation var a:=(unary TVar a).
Local Abbreviation pi A B:=(binary TPi A B).
Local Abbreviation K0 s:=(ArithmeticWorkerConstructionSetup.source (worker s)).
Local Abbreviation natf P a i:=(ArithmeticCheckerFacts.fact (syntax_table P) (Succ (syntax_bound P)) Natural [a;i]).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].

Definition classifier_value G O K J r k C n D E a i A y T F U
 (mk:derives G (conditions K)) (mj:derives G (conditions J)) (ni:derives G (natf K a i))
 (old:derives G (ArithmeticJointEnvironment.value O K J r k C n D E i A y T))
 (rf:derives G (replaced K r n E (var a) F)) (tf:derives G (typing J n D F U)):
 derives G (replaced K r n E A U).
Proof.
 pose proof (ArithmeticHereditaryFunctionLeaves.variable_value G (ArithmeticFusedBinderAssembly.worker K)
   r n E a i y F (ArithmeticFusedBinderAssembly.functional G K mk) ni ltac:(field old) rf) as ef.
 assert (matched:derives G (typing J n D F T)).
 { eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ old)))];
   split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact ef|split;[apply eq_reflexivity|exact tt]]]]. }
 pose proof (ArithmeticTypingFunctionality.type_unique G _ _ _ _ n D F T U
   (original_model _ _ mj) (normal_model _ _ mj) matched tf) as et.
 eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ (and_right _ _ _ old))].
 repeat split;first [apply eq_reflexivity|exact et].
Defined.

Definition classifier_lookup G O K J L r k C n D E a i A F U
 (mk:derives G (conditions K)) (mj:derives G (conditions J)) (ni:derives G (natf K a i))
 (old:derives G (ArithmeticJointEnvironment.witness O K J L r k C n D E i A))
 (rf:derives G (replaced K r n E (var a) F)) (tf:derives G (typing J n D F U)):
 derives G (replaced K r n E A U).
Proof.
 pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 L G
 (ArithmeticJointEnvironment.value (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
   (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 i) (up 2 A) (Var 1) (Var 0))).
 eapply (eliminate 2 L);[|exact old];unfold raise;rewrite replaced_rename.
 eapply (classifier_value _ (up_parameters 2 O) (up_parameters 2 K) (up_parameters 2 J)
 (up 2 r) (up 2 k) (up 2 C) (up 2 n) (up 2 D) (up 2 E) (up 2 a) (up 2 i) (up 2 A) (Var 1) (Var 0) (up 2 F) (up 2 U)).
 - pose proof (mv _ mk) as h;rewrite conditions_rename in h;exact h.
 - pose proof (mv _ mj) as h;rewrite conditions_rename in h;exact h.
 - pose proof (mv _ ni) as h;rewrite ArithmeticCheckerFacts.fact_rename in h;exact h.
 - apply here.
 - pose proof (mv _ rf) as h;rewrite replaced_rename,ArithmeticArgumentPruning.unary_rename in h;exact h.
 - pose proof (mv _ tf) as h;rewrite typing_rename in h;exact h.
Defined.

Definition classifier G O K J L r k C n D E a A F U
 (mo:derives G (conditions O)) (mk:derives G (conditions K)) (mj:derives G (conditions J))
 (cover:derives G (Le (syntax_bound O) (syntax_bound K)))
 (env:derives G (ArithmeticJointEnvironment.environment O K J L r k C n D E))
 (src:derives G (typing O k C (var a) A)) (rf:derives G (replaced K r n E (var a) F))
 (tf:derives G (typing J n D F U)):derives G (replaced K r n E A U).
Proof.
 eapply (ArithmeticFusedFutureLeaves.read G true O k C a A _ mo src);intros H f mv i ni data.
 pose proof (mv _ mk) as mk';pose proof (mv _ mj) as mj';pose proof (mv _ mo) as mo';rewrite conditions_rename in mk',mj',mo'.
 pose proof (mv _ rf) as rr;rewrite replaced_rename,ArithmeticArgumentPruning.unary_rename in rr.
 pose proof (mv _ tf) as tt0;rewrite typing_rename in tt0.
 pose proof (mv _ env) as ee;rewrite ArithmeticJointEnvironment.environment_rename in ee.
 rewrite replaced_rename;eapply (classifier_lookup H (rename_parameters f O) (rename_parameters f K) (rename_parameters f J)
   (rn f L) (rn f r) (rn f k) (rn f C) (rn f n) (rn f D) (rn f E) (rn f a) i);[exact mk'|exact mj'| | |exact rr|exact tt0].
 - eapply ArithmeticModelCarrier.original_fact;[exact (mv _ cover)|exact (original_model _ _ mo')|exact (original_model _ _ mk')|exact ni].
 - eapply ArithmeticJointEnvironment.use;[exact ee|exact (and_right _ _ _ data)|exact (and_left _ _ _ data)].
Defined.
Definition from_call G O S0 s v mode witness q k C E t B a A F U
 (call:derives G (ArithmeticFusedCapturedIndexCall.inputs mode witness O S0 s v q k C E t B))
 (src:derives G (typing O k C (var a) A)) (rf:derives G (replaced (K0 s) Zero (depth v) E (var a) F))
 (tf:derives G (typing (interpretation s) (depth v) (context v) F U)):
 derives G (replaced (K0 s) Zero (depth v) E A U).
Proof.
 assert (st:derives G (start s v)) by (field call).
 assert (fund:derives G (ArithmeticFusedFutureCompactChoice.funded (maps s) (worker s) (width s) (duration s))) by (field call).
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ st)))) as interp.
 pose proof (and_left _ _ _ (and_right _ _ _ interp)) as mj.
 pose proof (ArithmeticFusedCapturedNumerics.worker_conditions G s v st) as mk.
 pose (Q:=ArithmeticFusedCapturedPrefix.target s v);pose (L:=ArithmeticFusedAtomicAppendBudget.budget (bound s)).
 assert (state:derives G (ArithmeticFusedClosureEnvironment.state_index_at O S0 Q (K0 s) (bound s) q k C (depth v) (context v) E)) by (field call).
 assert (rr:derives G (ArithmeticFusedFutureLiftedReplay.input (ArithmeticFusedFutureFrameEntries.classifier s) (physical s) (K0 s)
 (bound s) (arity v) (domain v) (depth v) (env v))) by (field st).
 assert (ce:derives G (ArithmeticSupportedAtomicInterpretation.frame Q (interpretation s) L (depth v) (context v) Zero (depth v) (context v))).
 { eapply ArithmeticFusedComputedArgument.context_frame.
   - apply and_intro;[field call|exact (and_right _ _ _ interp)].
   - eapply transitive;[|apply ArithmeticFusedFutureGuardedBinder.worker_room].
     eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.input_size|].
     eapply transitive;[apply ArithmeticFusedAtomicAppendBudget.raw_price|field (and_left _ _ _ rr)].
   - exact (ArithmeticFusedCapturedPrefix.target_scope G s v st).
   - field call. }
 eapply (classifier G O (K0 s) (interpretation s) L Zero k C (depth v) (context v) E a A F U).
 - field call.
 - exact mk.
 - exact mj.
 - eapply transitive;[apply ArithmeticFusedCapturedNumerics.syntax_old|].
   eapply transitive;[|apply (ArithmeticFusedCapturedNumerics.width_syntax G s fund)];field call.
 - eapply (ArithmeticSupportedAtomicInterpretation.environment G O S0 Q (K0 s) (interpretation s) L
   Zero k C (depth v) (context v) Zero k C (depth v) (context v) E);[exact ce|field state|field state].
 - exact src.
 - exact rf.
 - exact tf.
Defined.

(** The product worker row itself contains the shifted environment used
    under the binder. Recover it together with both matched children. *)
Definition product G K r n E A B X Z Goal (mk:derives G (conditions K))
 (parent:derives G (replaced K r n E (pi A B) (pi X Z)))
 (next:forall H f,ArithmeticFusedZeroFrameWitnesses.move G H f->forall Y,
   derives H (ArithmeticSupportedLiftResult.shifted (rename_parameters f K) (rn f E) Y)->
   derives H (ArithmeticFusedSpineBinder.parts (rename_parameters f K) (rn f r) (rn f n) (rn f E) Y
   (rn f A) (rn f B) (rn f X) (rn f Z))->derives H (rename_formula f Goal)):derives G Goal.
Proof.
 pose (w:=worker_bound K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K));pose (T:=worker_table K).
 pose proof (ArithmeticHereditaryInversion.replace_invert G TPi w R d T (Succ w) r n E
   (ArithmeticTreeCodes.pair_term A B) (pi X Z) (worker_model G K mk) parent) as cases.
 change (ArithmeticHereditaryInversion.replace_cases TPi) with
 (ArithmeticHereditaryInversion.replace_cases (ArithmeticHereditaryFunctionBinder.binder_tag false)) in cases.
 rewrite ArithmeticHereditaryFunctionBinder.binder_cases in cases.
 eapply ArithmeticRelativeHornCases.run;[|exact cases];split;[|exact tt].
 unfold ArithmeticRelativeHornCases.branch;rewrite ArithmeticHereditaryFunctionBinder.binder_size;unfold raise.
 lazymatch goal with |-derives (?Q::?Tail) _=>
 let mv:=constr:(ArithmeticFusedZeroFrameWitnesses.raised 8 w G Q) in
 let rule:=constr:(ArithmeticHereditaryProgram.replace_binder TPi) in
 let xs:=constr:([r;n;E;pi A B;pi X Z]) in
 let op:=constr:(ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace) in
 let ys:=constr:([Var 0;Var 1;Var 2;pi (Var 3) (Var 4);pi (Var 5) (Var 6)]) in
 pose proof (ArithmeticRelativeHornArguments.argument (Q::Tail) rule R d T (Succ w) op ys xs 2 eq_refl (here _ _)) as ee;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise (Q::Tail) rule R d T (Succ w)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace xs) 1
 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvShift) [Var 2;Var 7] ltac:(cbn;lia) eq_refl (here _ _)) as sh;
 rewrite ArithmeticHereditaryFunctionBinder.binder_size in ee,sh;
 assert (shift:derives (Q::Tail) (ArithmeticSupportedLiftResult.shifted (up_parameters 8 K) (up 8 E) (Var 7)))
 by (eapply ArithmeticFactTransport.transport;[|exact sh];split;[exact ee|split;[apply eq_reflexivity|exact tt]]);
 eapply (next _ _ mv (Var 7) shift);
 eapply (ArithmeticFusedSpineBinder.children _ (up_parameters 8 K) false);[|exact shift|];
 [pose proof (mv _ mk) as h;rewrite conditions_rename in h;exact h|
  pose proof (mv _ parent) as h;rewrite replaced_rename,!ArithmeticBinaryConstructors.binary_rename in h;exact h] end.
Defined.
End ArithmeticFusedTerminalChildren.
Print Assumptions ArithmeticFusedTerminalChildren.from_call.
Print Assumptions ArithmeticFusedTerminalChildren.product.
