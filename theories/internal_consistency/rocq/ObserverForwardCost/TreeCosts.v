(** Dispatch on the seven clauses of the checked original Substitute row. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticTreeCodes
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments ArithmeticClauseFormula ArithmeticGroundHornSyntax
 ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticFactTransport ArithmeticBinaryConstructors.
From ObserverSubstitution Require Import VariableWitness ShiftResources.
From ObserverSubstitution Require Import ForwardBank CutInduction.
From ObserverForwardCost Require Import Bank Induction JoinMeasured Fields LeafCosts NodeCosts.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases
 ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax ArithmeticClauseArguments.ArithmeticClauseArguments.
Lemma canonical G P k a E F u b y q d k' u' b' y'
 (A:derives G (aligned P k a E F u)) (O:derives G (old P Tree [a;E;b;q;d])) (C:derives G (rawf P Substitute [k;u;b;y]))
 (e0:derives G (Eq k' k)) (e1:derives G (Eq u' u)) (e2:derives G (Eq b' b)) (e3:derives G (Eq y' y))
 (go:derives G (aligned P k' a E F u')->derives G (old P Tree [a;E;b';q;d])->derives G (rawf P Substitute [k';u';b';y'])->
 derives G (rebuilt P true a F y' q d)):derives G (rebuilt P true a F y q d).
Proof. eapply rebuilt_b;[exact e3|apply go].
 - eapply aligned_k;[apply symmetry;exact e0|eapply aligned_u;[apply symmetry;exact e1|exact A]].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [a;E;b;q;d]);[|exact O];repeat split;first [apply eq_reflexivity|apply symmetry;exact e2|exact tt].
 - eapply (ArithmeticFactTransport.transport _ _ _ _ [k;u;b;y]);[|exact C];repeat split;first [apply symmetry;assumption|exact tt].
Qed.
Local Ltac original_fields c:=
 let h:=eval cbv beta iota delta [subst_sort subst_below subst_selected subst_above subst_binder subst_application make head] in (head c) in
 lazymatch h with invoke Substitute ?fs=>constr:(fs) end.
Local Ltac raw_prem n opcode fields:=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?c ?R ?w ?call=>
 exact (ArithmeticClauseArguments.premise _ c R w call n opcode fields ltac:(cbn;lia) eq_refl (here _ _)) end end.
Local Ltac comparison:=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?c ?R ?w ?call=>
 exact (and_left _ _ _ (tests _ c R w call (here _ _))) end end.
Theorem step G P k a E F u b y q d (M:derives G (ready P)) (I:derives G (prior P d))
 (O:derives G (old P Tree [a;E;b;q;d])) (C:derives G (rawf P Substitute [k;u;b;y]))
 (Alg:derives G (aligned P k a E F u)):
 derives G (rebuilt P true a F y q d).
Proof. pose proof (and_left _ _ _ M) as m.
 eapply checker;[|exact (and_left _ _ _ m)|exact (and_left _ _ _ C)|exact (and_right _ _ _ C)].
 change (branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
 G (raw_bound P) (raw_table P) (Succ(raw_bound P)) (invoke Substitute [k;u;b;y]) (rebuilt P true a F y q d)).
 cbn [branches];repeat split;unfold branch.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?ctx) _=>
 pose (mv:=enter ctx n v mat);lazymatch mat with matrix ?c ?R ?w (invoke Substitute ?args)=>
 let fs:=original_fields c in
 pose proof (argument _ c R w Substitute fs args 0 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as ek;
 pose proof (argument _ c R w Substitute fs args 1 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eu;
 pose proof (argument _ c R w Substitute fs args 2 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eb;
 pose proof (argument _ c R w Substitute fs args 3 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as ey end end.
 all:unfold ArithmeticQuantifierBlocks.raise;output;carry mv I;carry mv M;
 eapply canonical;[move_row mv Alg|move_row mv O|move_row mv C|exact ek|exact eu|exact eb|exact ey|intros alg obs cut].
 - eapply sort_case; eassumption.
 - eapply (free_case _ _ false);[exact M|exact alg|exact obs|exact cut|raw_prem 1 Natural [Var 2;Var 3]|raw_prem 1 Natural [Var 2;Var 3]|comparison].
 - eapply selected_case;[exact M|exact alg|exact obs|exact cut|raw_prem 1 Natural [Var 2;Var 0] ].
 - eapply (free_case _ _ true);[exact M|exact alg|exact obs|exact cut|raw_prem 1 Natural [Var 2;Succ (Var 4)]|raw_prem 2 Natural [Var 3;Var 4]|comparison].
 - apply false_elim;eapply no_product;[exact (and_left _ _ _ M)|exact obs].
 - eapply NodeCosts.lambda;[exact M|exact I|exact cut|raw_prem 0 Shift [Zero;Var 1;Var 6]|raw_prem 2 Substitute [Succ (Var 0);Var 6;Var 3;Var 5]|exact alg|exact obs ].
 - eapply NodeCosts.application;[exact M|exact I|exact cut|raw_prem 0 Substitute [Var 0;Var 1;Var 2;Var 4]|raw_prem 1 Substitute [Var 0;Var 1;Var 3;Var 5]|exact alg|exact obs ].
Qed.
Print Assumptions step.
