(** A lookup ending in a sort already contains the grade's original
    Natural witness. Both lookup clauses conclude with an actual Shift,
    whose only sort-output clause checks that same numeral. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHornCases ArithmeticClauseArguments ArithmeticLookupCases ArithmeticArgumentPruning ArithmeticSelectedCodomainLeaves
 ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticDomainSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula
 ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticDomainDeductions.
Module ArithmeticFusedSymbolicLookupGrade.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation srt:=(unary TSort).
Local Abbreviation clause:=ArithmeticLookupCases.clause. Local Abbreviation br:=ArithmeticHornCases.branch. Local Abbreviation xt:=(binary GExtend).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition numeric G W R k t a X (mr:derives G (model W R (Succ W)))(sh:derives G (fact R (Succ W) Shift [k;t;srt a]))
 (go:forall J f v,mv G J f->derives J (fact (rn f R)(Succ(rn f W)) Natural [rn f a;v])->derives J (rename_formula f X)):derives G X.
Proof.
 eapply ArithmeticHornCases.run;[|exact (ArithmeticArgumentPruning.checker G Shift 2 TSort [shift_sort] ArithmeticSelectedCodomainLeaves.shift_sort_output W R (Succ W)[k;t;srt a]a eq_refl mr sh)].
 split;[|exact tt];unfold br,ArithmeticQuantifierBlocks.raise;pose(f:=fun i=>3+i).
 match goal with |- derives (?F::?C) _=>pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block 3 G W F);pose(mx:=here C F) end.
 pose proof (ArithmeticClauseArguments.argument J shift_sort R (Succ W) Shift [Var 0;srt(Var 1);srt(Var 1)][k;t;srt a]2 eq_refl mx) as e.
 change (derives J (Eq(srt(Var 1))(rn f(srt a)))) in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 pose (name:=ArithmeticTreeDeductions.unary_injective _ _ _ _ e).
 pose (p:=ArithmeticClauseArguments.premise J shift_sort R (Succ W)(invoke Shift [k;t;srt a])0 Natural [Var 1;Var 2]ltac:(cbn;lia)eq_refl mx).
 eapply (go J f (Var 2)m);eapply ArithmeticFactTransport.transport;[|exact p];eqs.
Qed.
Definition branch G step W R C i a X (mr:derives G (model W R (Succ W)))
 (go:forall J f v,mv G J f->derives J (fact (rn f R)(Succ(rn f W)) Natural [rn f a;v])->derives J (rename_formula f X)):
 br (clause step) G W R (Succ W)(invoke Lookup [C;i;srt a])X.
Proof.
 unfold br,ArithmeticQuantifierBlocks.raise. pose (l:=local_count(clause step)). pose (f:=fun i=>l+i).
 match goal with |- derives (?F::?C) _=>pose(J:=F::C);pose(m:=ArithmeticSourceModelWitnesses.under_block l G W F);pose(mx:=here C F) end.
 pose proof (ArithmeticClauseArguments.argument J (clause step) R (Succ W) Lookup
 [xt(Var 0)(Var 1);ArithmeticLookupCases.index step;ArithmeticLookupCases.output step][C;i;srt a]2 (ArithmeticLookupCases.head_exact step)mx) as e.
 change (derives J (Eq (ArithmeticLookupCases.output step)(rn f(srt a)))) in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 pose (p:=ArithmeticLookupCases.shift_premise J step R (Succ W)(invoke Lookup [C;i;srt a])mx).
 pose proof (m _ mr) as mm;rewrite model_rename in mm.
 eapply (numeric J (rn f W)(rn f R) Zero (if step then Var 3 else Var 1)(rn f a));[exact mm|eapply ArithmeticFactTransport.transport;[|exact p];eqs|].
 intros K g v move nv;rewrite ArithmeticDomainSyntax.rename_formula_comp;rewrite !ArithmeticEquality.rename_term_comp in nv.
 exact (go K (fun i=>g(f i))v (ArithmeticSourceStageSelection.compose _ _ _ _ _ m move)nv).
Qed.
Definition lookup G W R C i a X (mr:derives G (model W R (Succ W)))(line:derives G (fact R (Succ W) Lookup [C;i;srt a]))
 (go:forall J f v,mv G J f->derives J (fact (rn f R)(Succ(rn f W)) Natural [rn f a;v])->derives J (rename_formula f X)):derives G X.
Proof. eapply ArithmeticHornCases.checker;[|exact mr|exact (and_left _ _ _ line)|exact (and_right _ _ _ line)].
 split;[exact (branch G false W R C i a X mr go)|split;[exact (branch G true W R C i a X mr go)|exact tt]]. Qed.
End ArithmeticFusedSymbolicLookupGrade.
Print Assumptions ArithmeticFusedSymbolicLookupGrade.lookup.
