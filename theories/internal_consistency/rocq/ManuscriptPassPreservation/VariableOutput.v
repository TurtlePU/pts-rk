(** The predecessor's written index is recovered from the substitution
    which the machine already performed. No fresh numeral allocation. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticOrderDeductions
 ArithmeticConstructorInversion ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards
 ArithmeticGroundHornSyntax ArithmeticHornCases ArithmeticClauseArguments ArithmeticBoundedQuantifierBlocks
 ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticSuccessorDeductions
 ArithmeticCheckerRules ArithmeticArgumentPruning ArithmeticSubstitutionVariableValues ArithmeticTypedVariable
 ArithmeticDomainDeductions ArithmeticFactTransport ArithmeticHornProofs.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Definition reject G W R v a i x r Z (ne:Above<>r)(M:derives G(model W R(Succ W)))(N:derives G(fact R(Succ W)Natural [a;Succ i])):
 ArithmeticHornCases.branch (clause r) G W R(Succ W)(invoke Substitute [Zero;v;unary TVar a;x]) Z.
Proof.
 unfold ArithmeticHornCases.branch;apply false_elim.
 pose(k:=ArithmeticClauseFormula.local_count(clause r)).
 match goal with |-derives (?F::_) _=>pose(act:=ArithmeticSourceModelWitnesses.under_block k G W F) end.
 pose proof(act _ M)as mm;rewrite model_rename in mm.
 pose proof(act _ N)as nn;rewrite fact_rename in nn.
 pose(agree:=input_agreement _ r W R Zero v a (Succ i) x mm nn (here _ _)).
 pose(bad:=ArithmeticSubstitutionVariableGuards.clause_side _ r R W Zero v a (Succ i) x agree (here _ _)).
 eapply(ArithmeticSubstitutionVariableGuards.side_conflict _ Above r _ _ ne);[apply ArithmeticSuccessorDeductions.successor_monotone,zero|exact bad].
Qed.
Theorem predecessor G W R v a i x Z (M:derives G(model W R(Succ W)))
 (N:derives G(fact R(Succ W)Natural[a;Succ i]))(X:derives G(fact R(Succ W)Substitute[Zero;v;unary TVar a;x]))
 (use:forall J f,mv G J f->forall j,derives J(fact(rn f R)(Succ(rn f W))Natural[j;rn f i])->
 derives J(Eq(unary TVar j)(rn f x))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply ArithmeticHornCases.run;[|exact(ArithmeticConstructorInversion.substitution_invert G TVar W R (Succ W) Zero v a x M X)].
 change(ArithmeticHornCases.branches [clause Below;clause Selected;clause Above] G W R(Succ W)(invoke Substitute [Zero;v;unary TVar a;x]) Z).
 split;[exact(reject G W R v a i x Below Z ltac:(discriminate) M N)|split;[exact(reject G W R v a i x Selected Z ltac:(discriminate) M N)|split;[|exact tt]]].
 unfold ArithmeticHornCases.branch;change (ArithmeticClauseFormula.local_count(clause Above)) with 5.
 match goal with |-derives (?F::?C) _=>pose(m:=ArithmeticSourceModelWitnesses.under_block 5 G W F);pose(row:=here C F) end.
 pose proof(m _ M)as mm;rewrite model_rename in mm. pose proof(m _ N)as nn;rewrite fact_rename in nn.
 pose(agree:=input_agreement _ Above W R Zero v a (Succ i) x mm nn row).
 pose(eq_i:=imp_elim _ _ _ (arithmetic _ _ (successor_injective _ _)) (and_right _ _ _ (and_right _ _ _ agree))).
 apply(use _ _ m (Var 3));[|exact(output_equation _ Above R (Succ W) Zero v a x row)].
 eapply(ArithmeticFactTransport.transport _ _ _ _ [Var 3;Var 4]);[split;[apply eq_reflexivity|split;[exact eq_i|exact tt]]|].
 exact(ArithmeticClauseArguments.premise _ subst_above R (Succ W) _ 2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl row).
Qed.
