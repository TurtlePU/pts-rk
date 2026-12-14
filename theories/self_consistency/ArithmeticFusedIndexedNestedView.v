(** Invert the three actual clauses of the paired environment relation once. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCheckerProgram
 ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticRelativeHornSyntax ArithmeticRelativeHornCases
 ArithmeticRelativeHornArguments ArithmeticEnvironmentMapSetup ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedNestedRelation ArithmeticFusedIndexedNestedSetup.
Module ArithmeticFusedIndexedNestedView.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Module A:=ArithmeticFusedIndexedNestedSetup.ArithmeticFusedIndexedNestedSetup.
Module R:=ArithmeticFusedIndexedNestedRelation.ArithmeticFusedIndexedNestedRelation.
Module M:=ArithmeticEnvironmentMapSetup.ArithmeticEnvironmentMapSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation rel:=A.related.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation var:=(unary TVar).
Definition number P a j:=ArithmeticCheckerFacts.fact (M.completion_table (A.core P)) (Succ (M.completion_bound (A.core P))) Natural [a;j].
Definition view G P j w E F X (init:derives G (A.graph P)) (h:derives G (rel P j w E F))
 (nil:forall H f,move G H f->derives H (Eq (atom GEmpty) (rn f E))->derives H (Eq (atom GEmpty) (rn f F))->derives H (rename_formula f X))
 (regular:forall H f,move G H f->forall E0 F0 x y,
  derives H (Eq (ext E0 x) (rn f E))->derives H (Eq (ext F0 y) (rn f F))->
  derives H (rel (A.rename_parameters f P) (rn f j) (rn f w) E0 F0)->
  derives H (M.shifted (A.core (A.rename_parameters f P)) (rn f j) x y)->derives H (rename_formula f X))
 (selected:forall H f,move G H f->forall E0 F0 a,
  derives H (Eq (ext E0 (rn f w)) (rn f E))->derives H (Eq (ext F0 (var a)) (rn f F))->
  derives H (rel (A.rename_parameters f P) (rn f j) (rn f w) E0 F0)->
  derives H (number (A.rename_parameters f P) a (rn f j))->derives H (rename_formula f X)):derives G X.
Proof.
 pose (b:=A.limit P). pose (r:=M.completion_table (A.core P)). pose (d:=Succ (M.completion_bound (A.core P))). pose (t:=A.table P).
 eapply R.cases;[|exact init|exact h]. split;[|split;[|split;[|exact tt]]].
 - unfold ArithmeticRelativeHornCases.branch,raise.
   match goal with |-derives ?H _=>let arg:=constr:(ArithmeticRelativeHornArguments.argument H R.nil_rule r d t (Succ b) Context [Var 0;Var 1;atom GEmpty;atom GEmpty] [j;w;E;F]) in
   pose proof (arg 2 eq_refl (here _ _)) as le;pose proof (arg 3 eq_refl (here _ _)) as ri end.
   eapply (nil _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 b G _));[exact le|exact ri].
 - unfold ArithmeticRelativeHornCases.branch,raise.
   match goal with |-derives ?H _=>let arg:=constr:(ArithmeticRelativeHornArguments.argument H R.shift_rule r d t (Succ b) Context [Var 0;Var 1;ext (Var 2) (Var 4);ext (Var 3) (Var 5)] [j;w;E;F]) in
   pose proof (arg 2 eq_refl (here _ _)) as le;pose proof (arg 3 eq_refl (here _ _)) as ri;
   pose proof (arg 0 eq_refl (here _ _)) as ej;pose proof (arg 1 eq_refl (here _ _)) as ew;
   pose proof (ArithmeticRelativeHornArguments.recursive_premise H R.shift_rule r d t (Succ b) (R.query j w E F) 0 Context [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as tail;
   pose proof (ArithmeticRelativeHornArguments.external_premise H R.shift_rule r d t (Succ b) (R.query j w E F) 0 Shift [Var 0;Var 4;Var 5] ltac:(cbn;lia) eq_refl (here _ _)) as edge end.
   eapply (regular _ (fun i=>6+i) (ArithmeticFusedZeroFrameWitnesses.raised 6 b G _) (Var 2) (Var 3) (Var 4) (Var 5));[exact le|exact ri| |].
   + eapply ArithmeticFactTransport.transport;[|exact tail]. split;[exact ej|split;[exact ew|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact edge]. split;[exact ej|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]].
 - unfold ArithmeticRelativeHornCases.branch,raise.
   match goal with |-derives ?H _=>let arg:=constr:(ArithmeticRelativeHornArguments.argument H R.hole_rule r d t (Succ b) Context [Var 0;Var 1;ext (Var 2) (Var 1);ext (Var 3) (var (Var 4))] [j;w;E;F]) in
   pose proof (arg 2 eq_refl (here _ _)) as le;pose proof (arg 3 eq_refl (here _ _)) as ri;
   pose proof (arg 0 eq_refl (here _ _)) as ej;pose proof (arg 1 eq_refl (here _ _)) as ew;
   pose proof (ArithmeticRelativeHornArguments.recursive_premise H R.hole_rule r d t (Succ b) (R.query j w E F) 0 Context [Var 0;Var 1;Var 2;Var 3] ltac:(cbn;lia) eq_refl (here _ _)) as tail;
   pose proof (ArithmeticRelativeHornArguments.external_premise H R.hole_rule r d t (Succ b) (R.query j w E F) 0 Natural [Var 4;Var 0] ltac:(cbn;lia) eq_refl (here _ _)) as edge end.
   eapply (selected _ (fun i=>5+i) (ArithmeticFusedZeroFrameWitnesses.raised 5 b G _) (Var 2) (Var 3) (Var 4));[|exact ri| |].
   + eapply transitivity;[apply ArithmeticBinaryConstructors.binary_equal;[apply eq_reflexivity|apply symmetry;exact ew]|exact le].
   + eapply ArithmeticFactTransport.transport;[|exact tail]. split;[exact ej|split;[exact ew|split;[apply eq_reflexivity|split;[apply eq_reflexivity|exact tt]]]].
   + eapply ArithmeticFactTransport.transport;[|exact edge]. split;[apply eq_reflexivity|split;[exact ej|exact tt]].
Defined.
End ArithmeticFusedIndexedNestedView.
Print Assumptions ArithmeticFusedIndexedNestedView.view.
