(** Expose the three accepted rows of a hereditary application at its actual rank. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticQuantifierBlocks
 ArithmeticBoundedQuantifierBlocks ArithmeticRelativeHornCases ArithmeticRelativeHornArguments ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticHereditaryProgram ArithmeticHereditaryFacts ArithmeticHereditaryNormalSetup ArithmeticHereditaryInversion ArithmeticTypedEnvironmentSyntax
 ArithmeticWorkerBodyZeroProjection ArithmeticSourceModelWitnesses ArithmeticNormalizedApplicationOrigin
 ArithmeticSourceBetaApplicationParts ArithmeticTypedReplacementSyntax ArithmeticHereditaryNormalSyntax ArithmeticFusedCapturedMemory.
Module ArithmeticFusedOuterPassOperands.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax.
Local Abbreviation app:= (binary TApp).
Local Abbreviation ren:=rename_parameters.
Local Abbreviation rn:=rename_term.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation op:=ArithmeticHereditaryProgram.slot.
Local Abbreviation rep:=ArithmeticHereditaryProgram.Replace.
Local Abbreviation ap:=ArithmeticHereditaryProgram.Apply.
Local Abbreviation rule:=ArithmeticHereditaryProgram.replace_application.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let t:=constr:(and_right _ _ _ h) in field t].
Definition images G K r n E f u y goal (m:derives G (conditions K))
 (row:derives G (replaced K r n E (app f u) y))
 (go:forall J g F U,ext G J g -> derives J (ArithmeticHereditaryFacts.fact (worker_table (ren g K)) (Succ (worker_bound (ren g K))) ap [rn g r;rn g n;F;U;rn g y]) ->
    derives J (replaced (ren g K) (rn g r) (rn g n) (rn g E) (rn g f) F) ->
    derives J (replaced (ren g K) (rn g r) (rn g n) (rn g E) (rn g u) U) -> derives J (rename_formula g goal)):
 derives G goal.
Proof.
 pose (W:=worker_bound K);pose (T:=worker_table K);pose (R:=syntax_table K);pose (d:=Succ (syntax_bound K)).
 eapply ArithmeticRelativeHornCases.run;[|exact (ArithmeticHereditaryInversion.replace_invert G TApp W R d T (Succ W)
 r n E (ArithmeticTreeCodes.pair_term f u) y (worker_model _ _ m) row)].
 split;[|exact tt];unfold ArithmeticRelativeHornCases.branch,raise.
 match goal with |-derives (?h::?H) _=>
 pose (g:=fun i=>8+i);pose (mv:=ArithmeticSourceModelWitnesses.under_block 8 G W h);
 let hd:=constr:([Var 0;Var 1;Var 2;app (Var 3) (Var 4);Var 7]) in let xs:=constr:([r;n;E;app f u;y]) in
 let arg:=constr:(ArithmeticRelativeHornArguments.argument (h::H) rule R d T (Succ W) (op rep) hd xs) in
 pose proof (arg 0 eq_refl (here H h)) as er;pose proof (arg 1 eq_refl (here H h)) as en;
 pose proof (arg 2 eq_refl (here H h)) as ee;pose proof (arg 3 eq_refl (here H h)) as et;
 pose proof (arg 4 eq_refl (here H h)) as ev;
 let pr:=constr:(ArithmeticRelativeHornArguments.recursive_premise (h::H) rule R d T (Succ W) (ArithmeticHereditaryProgram.query rep xs)) in
 pose proof (pr 0 (op rep) [Var 0;Var 1;Var 2;Var 3;Var 5] ltac:(cbn;lia) eq_refl (here H h)) as rf;
 pose proof (pr 1 (op rep) [Var 0;Var 1;Var 2;Var 4;Var 6] ltac:(cbn;lia) eq_refl (here H h)) as ru;
 pose proof (pr 2 (op ap) [Var 0;Var 1;Var 5;Var 6;Var 7] ltac:(cbn;lia) eq_refl (here H h)) as ra end.
 cbn [nth] in er,en,ee,et,ev;unfold up in et;rewrite ArithmeticBinaryConstructors.binary_rename in et.
 pose proof (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ et) as ef.
 pose proof (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ et) as eu.
 eapply (go _ g (Var 5) (Var 6) mv).
 - eapply ArithmeticFactTransport.transport;[|exact ra].
   repeat first [split|exact er|exact en|exact ev|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact rf].
   repeat first [split|exact er|exact en|exact ee|exact ef|apply eq_reflexivity|exact tt].
 - eapply ArithmeticFactTransport.transport;[|exact ru].
   repeat first [split|exact er|exact en|exact ee|exact eu|apply eq_reflexivity|exact tt].
Defined.
End ArithmeticFusedOuterPassOperands.
Print Assumptions ArithmeticFusedOuterPassOperands.images.
