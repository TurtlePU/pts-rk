(** The same reconstructed witness works in each destination that serves the
    returned bank. Earlier siblings can use the final destination unchanged. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkEnv.
From ObserverExpansion Require Rows WalkPaidSpec.
From ObserverSubstitution Require Import ShiftResources ShiftLookup.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition point z t k b q d ys e E u y F:=Imp(rawf(P z) Substitute[k;u;b;y])
 (Imp(old(P z)(opcode_of t)[z 9;E;y;q;d])(Imp(fits(P z)E F)(Imp(policy(P z)k E F)
 (Imp(accessible z F k ys)(new(P z)(opcode_of t)[z 9;F;b;q;e]))))).
Definition action z t k b q d ys e:=ArithmeticBoundedQuantifierBlocks.alls 4 (z 6)
 (point (CostProgram.act(fun j=>4+j)z) t (up 4 k)(up 4 b)(up 4 q)(up 4 d)(up 4 ys)(up 4 e)(Var 3)(Var 2)(Var 1)(Var 0)).
Definition template tag:=action(fun i=>Var(9+i)) tag(Var 0)(Var 1)(Var 2)(Var 3)(Var 6)(Var 8).
Lemma point_sub z t k b q d ys e E u y F s:subst_formula s(point z t k b q d ys e E u y F)=
 point(sub s z)t (subst_term s k)(subst_term s b)(subst_term s q)(subst_term s d)(subst_term s ys)(subst_term s e)
 (subst_term s E)(subst_term s u)(subst_term s y)(subst_term s F).
Proof. unfold point,rawf,old,new;cbn[subst_formula];rewrite !fact_subst,fits_sub,policy_sub,acc_sub;reflexivity. Qed.
Lemma point_ren z t k b q d ys e E u y F f:rename_formula f(point z t k b q d ys e E u y F)=
 point(CostProgram.act f z)t(rn f k)(rn f b)(rn f q)(rn f d)(rn f ys)(rn f e)(rn f E)(rn f u)(rn f y)(rn f F).
Proof. unfold point,rawf,old,new;cbn[rename_formula];rewrite !fact_rename,fits_ren,policy_ren,acc_ren;reflexivity. Qed.
Lemma point_ext z z' t k b q d ys e E u y F (eq:forall j,z j=z' j):point z t k b q d ys e E u y F=point z' t k b q d ys e E u y F.
Proof. unfold point,accessible,guarded,rawf,old,new,P,CostProgram.act;rewrite !eq;reflexivity. Qed.
Lemma action_sub z t k b q d ys e s:subst_formula s(action z t k b q d ys e)=
 action(sub s z)t(subst_term s k)(subst_term s b)(subst_term s q)(subst_term s d)(subst_term s ys)(subst_term s e).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;
 f_equal;apply point_ext;intro j;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma action_ren z t k b q d ys e f:rename_formula f(action z t k b q d ys e)=
 action(CostProgram.act f z)t(rn f k)(rn f b)(rn f q)(rn f d)(rn f ys)(rn f e).
Proof. unfold action;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;
 f_equal;apply point_ext;intro j;apply ArithmeticBoundedClauseSyntax.up_rename. Qed.
Lemma at_row z t k b q d xs ds ys es e:WalkInduction.value template z (WalkProgram.row t k b q d xs ds ys es e)=action z t k b q d ys e.
Proof. unfold WalkInduction.value,template;rewrite action_sub;destruct t;reflexivity. Qed.
Lemma small t:bounded(template t).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,accessible,guarded;repeat first[apply policy_bounded|apply fact_bounded|apply bounded_le|apply bounded_all|apply bounded_imp]. Qed.
Lemma use_action G z t k b q d ys e E u y F (M:derives G(setup z))(A:derives G(action z t k b q d ys e))
 (C:derives G(rawf(P z) Substitute[k;u;b;y]))(O:derives G(old(P z)(opcode_of t)[z 9;E;y;q;d]))
 (fit:derives G(fits(P z)E F))(pol:derives G(policy(P z)k E F))(ac:derives G(accessible z F k ys)):
 derives G(new(P z)(opcode_of t)[z 9;F;b;q;e]).
Proof. set(v:=fun j=>nth j [F;y;u;E] Zero). pose(m:=and_left _ _ _ M).
 assert(B:forall j,j<4->derives G(Le(v j)(z 6))).
 { intros [|[|[|[|j]]]] h;try lia.
   - exact(within _ (P z) _ m (destination _ (P z) _ _ (old_field _ (P z) _ _ 1 O) fit)).
   - apply WalkPaidSpec.inside;[exact M|eapply transitive;[exact(raw_field _ (P z) _ _ 3 C)|component m]].
   - apply WalkPaidSpec.inside;[exact M|eapply transitive;[exact(raw_field _ (P z) _ _ 1 C)|component m]].
   - apply WalkPaidSpec.inside;[exact M|eapply transitive;[exact(old_field _ (P z) _ _ 1 O)|component m]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 4 G _ _ v B A) as h;rewrite point_sub,!ArithmeticLocalAssignments.assign_up in h.
 rewrite (point_ext _ z) in h by (intro;apply ArithmeticLocalAssignments.assign_up).
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h C) O) fit) pol) ac).
Qed.
Lemma give G z t k b q d ys e (go:forall J f E u y F,mv G J f->
 derives J(rawf(P(CostProgram.act f z)) Substitute[rn f k;u;rn f b;y])->
 derives J(old(P(CostProgram.act f z))(opcode_of t)[rn f(z 9);E;y;rn f q;rn f d])->
 derives J(fits(P(CostProgram.act f z))E F)->derives J(policy(P(CostProgram.act f z))(rn f k)E F)->
 derives J(accessible(CostProgram.act f z)F(rn f k)(rn f ys))->
 derives J(new(P(CostProgram.act f z))(opcode_of t)[rn f(z 9);F;rn f b;rn f q;rn f e])):
 derives G(action z t k b q d ys e).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro;eapply(go _ _ (Var 3)(Var 2)(Var 1)(Var 0));
 [intros A h;do 5 apply under;apply ArithmeticBoundedQuantifierBlocks.push,h|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Ltac move_body mv h:=let m:=fresh in pose proof(mv _ h) as m;unfold rawf,old,new in m;
 rewrite ?action_ren,?inc_ren,?acc_ren,?fits_ren,?policy_ren,?setup_ren,?fact_rename in m;cbn[map rename_formula rename_term] in m;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in m;exact m.
Definition headroom G z t k b q d xs ds ys es e E F y
 (M:derives G(setup z))(graph:derives G(ask(z 1)(z 0)(WalkProgram.row t k b q d xs ds ys es e)))
 (O:derives G(old(P z)(opcode_of t)[z 9;E;y;q;d]))(fit:derives G(fits(P z)E F)):
 derives G(Le(invoke(opcode_of t)[z 9;F;b;q;e])(z 6)).
Proof. pose(m:=and_left _ _ _ M);apply(price _ (P z));[exact m|cbn;lia|].
 repeat split;first [exact tt|exact(destination _ (P z) _ _ (old_field _ (P z) _ _ 1 O) fit)|
 apply field;first[component M|eapply transitive;[first[exact(Rows.within _ _ _ _ _ 1 graph)|exact(Rows.within _ _ _ _ _ 2 graph)|exact(Rows.within _ _ _ _ _ 8 graph)]|component M]]].
Qed.
