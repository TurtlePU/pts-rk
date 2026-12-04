(** Root operand retraction and membership of the final bank under arbitrary binders. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkInduction.
From ObserverExpansion Require Rows.
From ObserverSubstitution Require Import ShiftResources ShiftLookup VariableWitness.
From ObserverSubstitution Require PullShift.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticGroundHornSyntax ArithmeticBoundedClauseSyntax
 ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticHornModelSubstitution ArithmeticLeastModelSubstitution ArithmeticClauseFormula.
From PTSrk.FiniteObservations Require Import LookupSpine ArgumentSelection.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticTermTowerBounds.ArithmeticTermTowerBounds ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation cell:=(binary GExtend).
Definition P (z:env):=Tables(z 3)(z 2)(z 4)(z 5)(z 6)(z 7)(z 8).
Definition setup (z:env):=And(models(P z))(And(Le(z 0)(z 8))(And(Le(iterate 500(z 8))(z 6))
 (And(Le(z 9)(z 8))(And(Le(z 10)(z 8))(Le(z 11)(z 8)))))).
Definition sub f (z:env) i:=subst_term f(z i).
Definition retraction z E u:=ArithmeticBoundedQuantifierBlocks.alls 2 (z 4)
 (Imp(old(P(CostProgram.act(fun j=>2+j)z)) Tree[up 2(z 9);up 2 E;up 2 u;Var 1;Var 0])
 (old(P(CostProgram.act(fun j=>2+j)z)) Tree[up 2(z 9);up 2(z 10);up 2(z 11);Var 1;Var 0])).
Definition paid z xs ds:=And(new(P z) Context[xs])(new(P z) Children[z 9;z 10;z 11;xs;ds]).
Definition included z xs ys:=BAll (z 0)
 (Imp(new(P(CostProgram.act S z)) Maximum[sh xs;Var 0])(new(P(CostProgram.act S z)) Maximum[sh ys;Var 0])).
Definition accessible z F k xs:=BAll (z 0)
 (Imp(new(P(CostProgram.act S z)) Maximum[sh xs;Var 0])(guarded(P(CostProgram.act S z))(sh F)(sh k)(Var 0))).
Lemma setup_ren z f:rename_formula f(setup z)=setup(CostProgram.act f z).
Proof. unfold setup;cbn [rename_formula];rewrite models_ren,iterate_rename;reflexivity. Qed.
Lemma setup_sub z s:subst_formula s(setup z)=setup(sub s z).
Proof. unfold setup,models,ObservationProgram.model;cbn [subst_formula];rewrite ArithmeticHornModelSubstitution.original_model_subst,
 !ArithmeticLeastModelSubstitution.least_subst,!ArithmeticHornModelSubstitution.relative_operator_subst,iterate_subst;reflexivity. Qed.
Lemma ret_ren z E u f:rename_formula f(retraction z E u)=retraction(CostProgram.act f z)(rn f E)(rn f u).
Proof. unfold retraction,old;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite !fact_rename;
 cbn [map rename_term P old_bound old_table];unfold CostProgram.act;fold(up 2);rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma ret_sub z E u s:subst_formula s(retraction z E u)=retraction(sub s z)(subst_term s E)(subst_term s u).
Proof. unfold retraction,old;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite !fact_subst;
 cbn [map subst_term P old_bound old_table];unfold CostProgram.act;fold(up 2);rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma paid_ren z xs ds f:rename_formula f(paid z xs ds)=paid(CostProgram.act f z)(rn f xs)(rn f ds).
Proof. unfold paid,new;cbn [rename_formula];rewrite !fact_rename;reflexivity. Qed.
Lemma paid_sub z xs ds s:subst_formula s(paid z xs ds)=paid(sub s z)(subst_term s xs)(subst_term s ds).
Proof. unfold paid,new;cbn [subst_formula];rewrite !fact_subst;reflexivity. Qed.
Lemma inc_sub z xs ys s:subst_formula s(included z xs ys)=included(sub s z)(subst_term s xs)(subst_term s ys).
Proof. unfold included,BAll,new;cbn[subst_formula];rewrite !fact_subst;cbn[map subst_term P new_bound new_table];unfold CostProgram.act;fold sh;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma inc_ren z xs ys f:rename_formula f(included z xs ys)=included(CostProgram.act f z)(rn f xs)(rn f ys).
Proof. unfold included,BAll,new;cbn[rename_formula];rewrite !fact_rename;cbn[map rename_term P new_bound new_table];unfold CostProgram.act;fold sh;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Lemma acc_sub z F k xs s:subst_formula s(accessible z F k xs)=accessible(sub s z)(subst_term s F)(subst_term s k)(subst_term s xs).
Proof. unfold accessible,BAll,guarded,new;cbn[subst_formula];rewrite !fact_subst,ArithmeticCallSyntax.invoke_subst;cbn[map subst_term P new_bound new_table];unfold CostProgram.act;fold sh;rewrite !ArithmeticDigitSubstitution.lift_shift;reflexivity. Qed.
Lemma acc_ren z F k xs f:rename_formula f(accessible z F k xs)=accessible(CostProgram.act f z)(rn f F)(rn f k)(rn f xs).
Proof. unfold accessible,BAll,guarded,new;cbn[rename_formula];rewrite !fact_rename,ArithmeticCallSyntax.invoke_rename;cbn[map rename_term P new_bound new_table];unfold CostProgram.act;fold sh;rewrite !ArithmeticFormulaActions.rename_shift;reflexivity. Qed.
Ltac move_env mv h:=let t:=fresh in pose proof(mv _ h) as t;unfold old,new,rawf in t;
 rewrite ?setup_ren,?ret_ren,?paid_ren,?inc_ren,?acc_ren,?fits_ren,?policy_ren,?fact_rename in t;cbn [map rename_formula rename_term] in t;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticBinaryConstructors.binary_rename in t;exact t.
Lemma pull G z E u q d (K:derives G(retraction z E u))(O:derives G(old(P z) Tree[z 9;E;u;q;d])):
 derives G(old(P z) Tree[z 9;z 10;z 11;q;d]).
Proof. set(v:=fun n=>nth n [d;q] Zero).
 assert(b:forall j,j<2->derives G(Le(v j)(z 4))) by (intros [|[|j]] h;first[exact(old_field _ (P z) _ _ 4 O)|exact(old_field _ (P z) _ _ 3 O)|lia]).
 pose proof(ArithmeticUniversalBlocks.assigned 2 G _ _ v b K) as h;unfold old in h;cbn [subst_formula] in h;rewrite !fact_subst in h;
 cbn [map subst_term P old_bound old_table] in h;unfold CostProgram.act in h;fold(up 2) in h;rewrite !ArithmeticLocalAssignments.assign_up in h;
 exact(imp_elim _ _ _ h O).
Qed.
Lemma root_pull G z:derives G(retraction z (z 10)(z 11)).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,here. Qed.
Lemma deeper_pull G z E u dom w (M:derives G(setup z))(K:derives G(retraction z E u))
 (S0:derives G(rawf(P z) Shift[Zero;u;w])):derives G(retraction z (cell E dom) w).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?m::?ctx) _=>pose(mv:=Rows.under_block 2 G (z 4)m);pose(o:=here ctx m) end.
 pose(f:=fun j:nat=>2+j);pose(z':=CostProgram.act f z).
 assert(md:derives _ (setup z')) by (move_env mv M).
 eapply(pull _ z' (rn f E)(rn f u));[move_env mv K|].
 eapply(PullShift.same_table _ true);[component (and_left _ _ _ md)|component (and_left _ _ _ md)|move_env mv S0|exact o].
Qed.
Lemma get_inc G z xs ys q (I:derives G(included z xs ys))(B:derives G(Le q(z 0)))
 (X:derives G(new(P z) Maximum[xs;q])):derives G(new(P z) Maximum[ys;q]).
Proof. pose proof(all_elim _ _ q I) as h;unfold inst,new in h;cbn [subst_formula] in h;rewrite !fact_subst in h;
 cbn [map subst_term P new_bound new_table replace_zero] in h;unfold CostProgram.act in h;fold sh in h;rewrite !instantiate_shift_term in h;exact(imp_elim _ _ _ (imp_elim _ _ _ h B) X). Qed.
Lemma get_acc G z F k xs q (I:derives G(accessible z F k xs))(B:derives G(Le q(z 0)))
 (X:derives G(new(P z) Maximum[xs;q])):derives G(guarded(P z) F k q).
Proof. pose proof(all_elim _ _ q I) as h;unfold inst,guarded,new in h;cbn [subst_formula] in h;rewrite !fact_subst,ArithmeticCallSyntax.invoke_subst in h;
 cbn [map subst_term P new_bound new_table replace_zero] in h;unfold CostProgram.act in h;fold sh in h;rewrite !instantiate_shift_term in h;exact(imp_elim _ _ _ (imp_elim _ _ _ h B) X). Qed.
Lemma give_inc G z xs ys (go:forall J f q,mv G J f->derives J(Le q(rn f(z 0)))->derives J(new(P(CostProgram.act f z)) Maximum[rn f xs;q])->
 derives J(new(P(CostProgram.act f z)) Maximum[rn f ys;q])):derives G(included z xs ys).
Proof. apply all_intro,imp_intro,imp_intro;eapply(go _ S (Var 0));[intros A h;apply under,under;exact(renaming _ _ S h)|apply under,here|apply here]. Qed.
Lemma give_acc G z F k xs (go:forall J f q,mv G J f->derives J(Le q(rn f(z 0)))->derives J(new(P(CostProgram.act f z)) Maximum[rn f xs;q])->
 derives J(guarded(P(CostProgram.act f z))(rn f F)(rn f k)q)):derives G(accessible z F k xs).
Proof. apply all_intro,imp_intro,imp_intro;eapply(go _ S (Var 0));[intros A h;apply under,under;exact(renaming _ _ S h)|apply under,here|apply here]. Qed.
Lemma base_acc G z E xs (M:derives G(setup z)):derives G(accessible z(cell E xs)Zero xs).
Proof. apply give_acc;intros J f q mv B X;rewrite ArithmeticBinaryConstructors.binary_rename;apply imp_intro;
 eapply LookupSpine.push_newest;[apply under;pose proof(mv _ M) as m;rewrite setup_ren in m;component (and_left _ _ _ m)|apply under;exact X|apply here]. Qed.
Lemma deeper_acc G z F k xs dom (M:derives G(setup z))(A:derives G(accessible z F k xs)):
 derives G(accessible z(cell F dom)(Succ k)xs).
Proof. apply give_acc;intros J f q mv B X;rewrite ArithmeticBinaryConstructors.binary_rename;apply imp_intro;
 eapply LookupSpine.push_old;[apply under;pose proof(mv _ M) as m;rewrite setup_ren in m;component (and_left _ _ _ m)| |apply here].
 eapply imp_elim;[apply under;eapply get_acc;[move_env mv A|exact B|exact X]|eapply transitive;[apply LookupSpine.tail_bound|apply here]]. Qed.
Lemma earlier G z F k xs ys (I:derives G(included z xs ys))(A:derives G(accessible z F k ys)):derives G(accessible z F k xs).
Proof. apply give_acc;intros J f q mv B X;eapply get_acc;[move_env mv A|exact B|eapply get_inc;[move_env mv I|exact B|exact X]]. Qed.
Print Assumptions deeper_pull.
Print Assumptions deeper_acc.
