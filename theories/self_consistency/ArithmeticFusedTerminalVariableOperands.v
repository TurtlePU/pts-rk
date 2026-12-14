(** In a captured application of two variables, observe both actual environment
    entries with the dependent types recovered from the same application row. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning
 ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticHereditaryInversion
 ArithmeticHereditaryProgram ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses
 ArithmeticSingleModelSelection ArithmeticFusedFutureGuardedWorld ArithmeticFusedCapturedMemory ArithmeticFusedCapturedSlots
 ArithmeticNormalizedApplicationOrigin ArithmeticFusedTerminalApplication ArithmeticFusedTerminalOperands.
Module ArithmeticFusedTerminalVariableOperands.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Module W:=ArithmeticFusedFutureGuardedWorld.ArithmeticFusedFutureGuardedWorld.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=rename_parameters.
Local Abbreviation var:=(unary TVar).
Local Abbreviation app:=(binary TApp).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation natural K a i:=(fact (syntax_table K) (Succ (syntax_bound K)) Natural [a;i]).
Definition entry G K r n E a y goal (mk:derives G (conditions K)) (old:derives G (replaced K r n E (var a) y))
 (next:forall J g i,ext G J g -> derives J (natural (ren g K) (rn g a) i) ->
   derives J (get (ren g K) (rn g E) i (rn g y)) -> derives J (rename_formula g goal)):derives G goal.
Proof.
 pose (R:=syntax_table K);pose (B:=Succ (syntax_bound K));pose (T:=worker_table K);pose (w:=worker_bound K).
 pose (rule:=ArithmeticHereditaryProgram.replace_variable).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TVar _ _ _ _ _ r n E a y (worker_model _ _ mk) old)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?raw::?J) _=>
 let xs:=constr:([r;n;E;var a;y]) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument (raw::J) rule R B T (Succ w) (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.Replace)
 [Var 0;Var 1;Var 2;var (Var 3);Var 5] xs) in
 pose proof (arg 2 eq_refl (here J raw)) as he;pose proof (arg 3 eq_refl (here J raw)) as ea;
 pose proof (arg 4 eq_refl (here J raw)) as hy;
 pose proof (ArithmeticRelativeHornArguments.external_premise (raw::J) rule R B T (Succ w)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace xs) 0 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl (here J raw)) as ix;
 pose proof (ArithmeticRelativeHornArguments.recursive_premise (raw::J) rule R B T (Succ w)
 (ArithmeticHereditaryProgram.query ArithmeticHereditaryProgram.Replace xs) 0 (ArithmeticHereditaryProgram.slot ArithmeticHereditaryProgram.EnvGet)
 [Var 2;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here J raw)) as look end.
 cbn [nth] in he,ea,hy;unfold up in ea;rewrite ArithmeticArgumentPruning.unary_rename in ea.
 pose proof (ArithmeticTreeDeductions.unary_injective _ TVar _ _ ea) as code.
 eapply (next _ (fun i=>6+i) (Var 4));[apply ArithmeticSourceModelWitnesses.under_block| |].
 - eapply ArithmeticFactTransport.transport;[|exact ix];split;[exact code|split;[apply eq_reflexivity|exact tt]].
 - eapply ArithmeticFactTransport.transport;[|exact look];split;[exact he|split;[apply eq_reflexivity|split;[exact hy|exact tt]]].
Defined.
Definition observations K J Q n D E a b y V F U A B ca av cb bv raw dc du:=
 And (Eq y (app F U)) (And (replaced K Zero n E (var a) F)
 (And (replaced K Zero n E (var b) U) (And (parts J n D F U V A B ca av cb bv raw dc du)
 (And (W.all Q n D F (pi A B)) (W.all Q n D U A))))).
Definition captured G O K J P Q W0 seed charge m q clock k C n D E a b B grade rank y V goal
 (mk:derives G (conditions K)) (mj:derives G (conditions J))
 (slots:derives G (ArithmeticFusedCapturedSlots.slots K J W0 seed charge n D E))
 (old:derives G (ArithmeticFusedCapturedMemory.answer_point O K J P Q m q clock k C n D E (app (var a) (var b)) B grade rank y V))
 (next:forall H g F U A Z ca av cb bv raw dc du,ext G H g ->
  derives H (observations (ren g K) (ren g J) (W.ren g W0) (rn g n) (rn g D) (rn g E)
   (rn g a) (rn g b) (rn g y) (rn g V) F U A Z ca av cb bv raw dc du) ->
  derives H (rename_formula g goal)):derives G goal.
Proof.
 eapply (ArithmeticFusedTerminalOperands.captured G O K J P Q m q clock k C n D E (var a) (var b) B grade rank y V goal mk mj old).
 intros H g F U mg shape rf ru L h A Z ca av cb bv raw dc du mh hp.
 pose (l:=fun i=>h (g i)).
 pose (mv:=ArithmeticSingleModelSelection.compose G H L g h mg mh).
 pose proof (mv _ mk) as km;rewrite conditions_rename in km.
 pose proof (mv _ slots) as sl;rewrite ArithmeticFusedCapturedSlots.slots_ren in sl.
 pose proof (mh _ shape) as sy;cbn [rename_formula] in sy;rewrite rename_term_comp,ArithmeticBinaryConstructors.binary_rename in sy.
 pose proof (mh _ rf) as rf0;rewrite replaced_rename,ArithmeticSingleModelSelection.model_comp,!rename_term_comp,ArithmeticArgumentPruning.unary_rename in rf0.
 pose proof (mh _ ru) as ru0;rewrite replaced_rename,ArithmeticSingleModelSelection.model_comp,!rename_term_comp,ArithmeticArgumentPruning.unary_rename in ru0.
 rewrite ArithmeticSingleModelSelection.model_comp,!rename_term_comp in hp.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 apply (next L l (rn h F) (rn h U) A Z ca av cb bv raw dc du mv).
 apply and_intro;[exact sy|apply and_intro;[exact rf0|apply and_intro;[exact ru0|apply and_intro;[exact hp|apply and_intro]]]].
 - apply (ArithmeticFusedTerminalApplication.terminal L (W.ren l W0) (rn l seed) (rn l charge) (rn l n) (rn l D) (rn h F) (pi A Z)).
   apply (ArithmeticFusedCapturedSlots.variable L (ren l K) (ren l J) _ _ _ _ _ (rn l E) (rn l a));[exact km|exact sl|exact rf0|exact (and_left _ _ _ hp)].
 - apply (ArithmeticFusedTerminalApplication.terminal L (W.ren l W0) (rn l seed) (rn l charge) (rn l n) (rn l D) (rn h U) A).
   apply (ArithmeticFusedCapturedSlots.variable L (ren l K) (ren l J) _ _ _ _ _ (rn l E) (rn l b));[exact km|exact sl|exact ru0|exact (and_left _ _ _ (and_right _ _ _ hp))].
Defined.
End ArithmeticFusedTerminalVariableOperands.
Print Assumptions ArithmeticFusedTerminalVariableOperands.entry.
Print Assumptions ArithmeticFusedTerminalVariableOperands.captured.
