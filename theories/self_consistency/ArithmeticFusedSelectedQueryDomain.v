(** Recover the binder's original unshifted product from the selected
    declaration. The two component shifts come from the same actual lookup. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticArgumentPruning ArithmeticConstructorInversion ArithmeticHornCases
 ArithmeticClauseFormula ArithmeticClauseArguments ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTreeCodes
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticFusedSelectedQueryLambda ArithmeticSelectedVariableClassifier
 ArithmeticTypedSourceProductTyping ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticSelectedProductRoot ArithmeticRankedLookupInterfaces
 ArithmeticDomainSyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedQueryDomain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticBinaryConstructors.ArithmeticBinaryConstructors.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation pi:=(binary TPi). Local Abbreviation env:=(binary GExtend). Local Abbreviation shift W R k u v:=(ArithmeticCheckerFacts.fact R(Succ W) Shift [k;u;v]).
Definition plan:ArithmeticArgumentPruning.plan Shift 2 TPi (ArithmeticCheckerInversion.selected Shift)[shift_binder TPi].
Proof. unfold ArithmeticCheckerInversion.selected;ArithmeticConstructorInversion.build_plan. Defined.
Definition shiftback G W R k A U V result (M:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(I:derives G(shift W R k A (pi U V)))
 (go:forall J f u v,mv G J f->derives J(Eq(rn f A)(pi u v))->derives J(shift (rn f W)(rn f R)(rn f k)u(rn f U))->
  derives J(shift (rn f W)(rn f R)(Succ(rn f k))v(rn f V))->derives J(rename_formula f result)):derives G result.
Proof.
 pose (cases:=ArithmeticArgumentPruning.checker G Shift 2 TPi _ plan W R (Succ W)[k;A;pi U V](ArithmeticTreeCodes.pair_term U V)eq_refl M I).
 eapply ArithmeticHornCases.run;[|exact cases];split;[|exact tt].
 unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
 match goal with |-derives ?K _=>
 let args:=constr:(ArithmeticClauseArguments.argument K (clause PiNode) R (Succ W) Shift
 [Var 0;pi (Var 1)(Var 2);pi (Var 3)(Var 4)][k;A;pi U V]) in
 pose proof (args 0 eq_refl (here _ _)) as cutoff;pose proof (args 1 eq_refl(here _ _)) as old;pose proof (args 2 eq_refl(here _ _)) as new;
 pose proof (first_premise K PiNode R (Succ W)(invoke Shift[k;A;pi U V])(here _ _)) as left;
 pose proof (second_premise K PiNode R (Succ W)(invoke Shift[k;A;pi U V])(here _ _)) as right end.
 rewrite local_size in cutoff,old,new;cbn [nth] in cutoff,old,new;unfold ArithmeticClauseFormula.up in new;rewrite binary_rename in new.
 eapply (go _ (fun i=>5+i)(Var 1)(Var 2));[apply ArithmeticSourceModelWitnesses.under_block|apply symmetry;exact old| |].
 - eapply ArithmeticFactTransport.transport;[|exact left];split;[exact cutoff|split;[apply eq_reflexivity|split;[eapply binary_first;exact new|exact tt]]].
 - eapply ArithmeticFactTransport.transport;[|exact right];split;[apply successor;exact cutoff|split;[apply eq_reflexivity|split;[eapply binary_second;exact new|exact tt]]].
Defined.
Local Abbreviation declared:=ArithmeticFusedSelectedQueryLambda.declaration.
Theorem from_lookup G P n D A U V result (M:derives G(conditions P))(K:derives G(declared P (Succ n)(env D A)Zero(pi U V)))
 (go:forall J f u v,mv G J f->derives J(Eq(rn f A)(pi u v))->
  derives J(shift (rn f(syntax_bound P))(rn f(syntax_table P)) Zero u(rn f U))->
  derives J(shift (rn f(syntax_bound P))(rn f(syntax_table P))(Succ Zero)v(rn f V))->derives J(rename_formula f result)):derives G result.
Proof.
 pose (raw:=original_model _ _ M).
 eapply (shiftback G (syntax_bound P)(syntax_table P) Zero A U V result raw);[exact (ArithmeticSelectedVariableClassifier.zero_shift _ _ _ _ _ _ raw(and_right _ _ _ K))|exact go].
Qed.
End ArithmeticFusedSelectedQueryDomain.
Print Assumptions ArithmeticFusedSelectedQueryDomain.from_lookup.
