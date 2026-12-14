(** Inspect the output column of original Shift. Recover the input constructor
    and simultaneous strict child edges, including both binary numeral rows. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticCheckerInversion ArithmeticConstructorInversion ArithmeticArgumentPruning
 ArithmeticClauseFormula ArithmeticClauseArguments ArithmeticBinaryConstructors ArithmeticHornProofs ArithmeticHornCases
 ArithmeticGroundHornSyntax ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticTreeCodes
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticFactTransport ArithmeticShiftIndex ArithmeticIndexBump.
From ObserverSubstitution Require Import VariableWitness.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticCheckerInversion.ArithmeticCheckerInversion ArithmeticConstructorInversion.ArithmeticConstructorInversion
 ArithmeticArgumentPruning.ArithmeticArgumentPruning ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticHornCases.ArithmeticHornCases ArithmeticClauseArguments.ArithmeticClauseArguments
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Lemma output_plan t:plan Shift 2 t (selected Shift) (shift_cases t).
Proof. destruct t;unfold selected,shift_cases;build_plan. Qed.
Lemma sort G W R k y a (M:derives G (model W R (Succ W)))
 (S0:derives G (fact R (Succ W) Shift [k;y;unary TSort a])):derives G (Eq y (unary TSort a)).
Proof. eapply run;[|exact (ArithmeticArgumentPruning.checker G Shift 2 TSort _ (output_plan TSort) W R (Succ W) [k;y;unary TSort a] a eq_refl M S0)].
 split;[exact(copy_branch shift_sort G W R (Succ W) Shift [Var 0;unary TSort (Var 1);unary TSort (Var 1)] [k;y;unary TSort a] 1 2 eq_refl eq_refl)|exact tt]. Qed.
Local Ltac args c actuals r :=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix _ ?R ?m (invoke Shift ?fields)=>
 exact (argument _ c R m Shift actuals fields r eq_refl (here _ _)) end end.
Lemma node G mode W R k s t y goal (M:derives G (model W R (Succ W)))
 (S0:derives G (fact R (Succ W) Shift [k;y;binary (tag mode) s t]))
 (go:forall J f x u,extension G J f->derives J (Eq (rn f y) (binary (tag mode) x u))->
 derives J (fact (rn f R) (Succ (rn f W)) Shift [rn f k;x;rn f s])->
 derives J (fact (rn f R) (Succ (rn f W)) Shift [next mode (rn f k);u;rn f t])->derives J (rename_formula f goal)):derives G goal.
Proof.
 eapply run;[|exact (ArithmeticArgumentPruning.checker G Shift 2 (tag mode) _ (output_plan (tag mode)) W R (Succ W) [k;y;binary (tag mode) s t] (pair_term s t) eq_refl M S0)].
 destruct mode;split;try exact tt;unfold branch.
 all:match goal with |-derives (?mat::?ctx) _=>lazymatch mat with matrix ?c ?T ?m (invoke Shift ?fields)=>
   let tag:=lazymatch c with shift_binder ?sym=>sym|shift_application=>constr:(TApp) end in
   let actuals:=constr:([Var 0;binary tag (Var 1) (Var 2);binary tag (Var 3) (Var 4)]) in
   pose proof (argument _ c T m Shift actuals fields 2 eq_refl (here ctx mat)) as eq;
   change (derives (mat::ctx) (Eq (binary tag (Var 3) (Var 4)) (binary tag (up 5 s) (up 5 t)))) in eq;
   eapply (go _ (fun i=>5+i) (Var 1) (Var 2));[apply enter|apply symmetry;args c actuals 1|
     eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1;Var 3]);[repeat split;first [args c actuals 0|eapply binary_first;exact eq|apply eq_reflexivity|exact tt]|
       exact(premise _ c T m (invoke Shift fields) 0 Shift _ ltac:(cbn;lia) eq_refl (here ctx mat))]|
     let cut:=lazymatch tag with TApp=>constr:(Var 0)|_=>constr:(Succ (Var 0)) end in
     eapply (ArithmeticFactTransport.transport _ _ _ _ [cut;Var 2;Var 4]);[repeat split;first [args c actuals 0|apply successor;args c actuals 0|eapply binary_second;exact eq|apply eq_reflexivity|exact tt]|
       exact(premise _ c T m (invoke Shift fields) 1 Shift _ ltac:(cbn;lia) eq_refl (here ctx mat))]]
 end end.
Qed.
Lemma variable G W R k y c j goal (M:derives G (model W R (Succ W)))
 (S0:derives G (fact R (Succ W) Shift [k;y;unary TVar c])) (N:derives G (fact R (Succ W) Natural [c;j]))
 (go:forall J f b i, extension G J f->derives J (Eq (rn f y) (unary TVar b))->
 derives J (fact (rn f R) (Succ (rn f W)) Natural [b;i])->derives J (ArithmeticIndexBump.bump (rn f k) i (rn f j))->
 derives J (rename_formula f goal)):derives G goal.
Proof.
 eapply run;[|exact (ArithmeticArgumentPruning.checker G Shift 2 TVar _ (output_plan TVar) W R (Succ W) [k;y;unary TVar c] c eq_refl M S0)].
 cbn [shift_cases branches];repeat split;unfold branch.
 all:match goal with |- derives (?mat::?ctx) _=>lazymatch mat with matrix ?r ?T ?m (invoke Shift ?fields)=>
  let n:=eval compute in (local_count r) in
  let out:=lazymatch r with shift_above=>constr:(Var 3)|_=>constr:(Var 1) end in
  let fs:=constr:([Var 0;unary TVar (Var 1);unary TVar out]) in
  pose (mv:=enter G n W mat);
  pose proof (argument _ r T m Shift fs fields 1 eq_refl (here ctx mat)) as eq;
  pose proof (premise _ r T m (invoke Shift fields) 0 Natural [Var 1;Var 2] ltac:(cbn;lia) eq_refl (here ctx mat)) as num;
  eapply (go _ (fun z=>n+z) (Var 1) (Var 2) mv (symmetry _ _ _ eq) num);
  eapply ArithmeticShiftIndex.index_action;[moved mv M|exact num|moved mv N|
   eapply (ArithmeticFactTransport.transport _ _ _ _ [up n k;up n y;unary TVar (up n c)]);[repeat split;first [apply symmetry;exact eq|apply eq_reflexivity|exact tt]|moved mv S0]]
 end end.
Qed.
Print Assumptions node.
Print Assumptions variable.
