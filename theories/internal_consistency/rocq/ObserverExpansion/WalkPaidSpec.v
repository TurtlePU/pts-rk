(** The accumulator is a literal formed domain with a checked operand payment
    at the root environment. Recursive observations may lie below any binder. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkEnv.
From ObserverExpansion Require TokenFlow OriginalApp BetaChildren Rows.
From ObserverSubstitution Require Import ShiftResources.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition formed z (tag:bool) q:=new(P z)(if tag then Scope else Context)[q].
Definition point z t k b q d xs ds ys es E u y:=Imp(rawf(P z) Substitute[k;u;b;y])
 (Imp(old(P z)(opcode_of t)[z 9;E;y;q;d])(Imp(formed z t q)
 (Imp(retraction z E u)(Imp(paid z xs ds)(paid z ys es))))).
Definition action z t k b q d xs ds ys es:=ArithmeticBoundedQuantifierBlocks.alls 3 (z 6)
 (point (CostProgram.act(fun j=>3+j)z) t (up 3 k)(up 3 b)(up 3 q)(up 3 d)(up 3 xs)(up 3 ds)(up 3 ys)(up 3 es)(Var 2)(Var 1)(Var 0)).
Definition template tag:=action (fun i=>Var(9+i)) tag (Var 0)(Var 1)(Var 2)(Var 3)(Var 4)(Var 5)(Var 6)(Var 7).
Lemma point_sub z t k b q d xs ds ys es E u y s:subst_formula s(point z t k b q d xs ds ys es E u y)=
 point (sub s z)t (subst_term s k)(subst_term s b)(subst_term s q)(subst_term s d)(subst_term s xs)(subst_term s ds)
 (subst_term s ys)(subst_term s es)(subst_term s E)(subst_term s u)(subst_term s y).
Proof. unfold point,formed,rawf,old,new;cbn[subst_formula];rewrite !fact_subst,ret_sub,!paid_sub;reflexivity. Qed.
Lemma point_ren z t k b q d xs ds ys es E u y f:rename_formula f(point z t k b q d xs ds ys es E u y)=
 point (CostProgram.act f z)t (rn f k)(rn f b)(rn f q)(rn f d)(rn f xs)(rn f ds)(rn f ys)(rn f es)(rn f E)(rn f u)(rn f y).
Proof. unfold point,formed,rawf,old,new;cbn[rename_formula];rewrite !fact_rename,ret_ren,!paid_ren;reflexivity. Qed.
Local Ltac simplify_env:=unfold point,formed,rawf,old,new,retraction,paid,sub,CostProgram.act,P;cbn [raw_bound raw_table old_bound old_table new_bound new_table].
Lemma action_sub z t k b q d xs ds ys es s:subst_formula s(action z t k b q d xs ds ys es)=
 action (sub s z)t (subst_term s k)(subst_term s b)(subst_term s q)(subst_term s d)(subst_term s xs)(subst_term s ds)(subst_term s ys)(subst_term s es).
Proof. unfold action;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;simplify_env;
 fold(up 3);rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma action_ren z t k b q d xs ds ys es f:rename_formula f(action z t k b q d xs ds ys es)=
 action (CostProgram.act f z)t (rn f k)(rn f b)(rn f q)(rn f d)(rn f xs)(rn f ds)(rn f ys)(rn f es).
Proof. unfold action;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;simplify_env;
 fold(up 3);rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma at_row z t k b q d xs ds ys es e:WalkInduction.value template z (WalkProgram.row t k b q d xs ds ys es e)=action z t k b q d xs ds ys es.
Proof. unfold WalkInduction.value,template;rewrite action_sub;destruct t;reflexivity. Qed.
Lemma small t:bounded(template t).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,formed,retraction,paid;repeat first [apply fact_bounded|apply bounded_imp|apply bounded_and|apply ArithmeticBoundedQuantifierBlocks.alls_bounded]. Qed.
Lemma inside G z x (M:derives G(setup z))(B:derives G(Le x(z 8))):derives G(Le x(z 6)).
Proof. eapply transitive;[exact B|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|component M]]. Qed.
Lemma use_action G z t k b q d xs ds ys es E u y (M:derives G(setup z))(A:derives G(action z t k b q d xs ds ys es))
 (C:derives G(rawf(P z) Substitute[k;u;b;y]))(O:derives G(old(P z)(opcode_of t)[z 9;E;y;q;d]))
 (Q:derives G(formed z t q))(R:derives G(retraction z E u))(X:derives G(paid z xs ds)):derives G(paid z ys es).
Proof. set(v:=fun j=>nth j [y;u;E] Zero).
 assert(B:forall j,j<3->derives G(Le(v j)(z 6))).
 { intros [|[|[|j]]] h;try lia. all:apply inside;[exact M|eapply transitive;[first[exact(raw_field _ (P z) _ _ 3 C)|exact(raw_field _ (P z) _ _ 1 C)|exact(old_field _ (P z) _ _ 1 O)]|component (and_left _ _ _ M)]]. }
 pose proof(ArithmeticUniversalBlocks.assigned 3 G _ _ v B A) as h;rewrite point_sub,!ArithmeticLocalAssignments.assign_up in h.
 unfold point,formed,rawf,old,new,retraction,paid,sub,CostProgram.act,P in h;cbn [raw_bound raw_table old_bound old_table new_bound new_table] in h;fold(up 3) in h;rewrite !ArithmeticLocalAssignments.assign_up in h.
 exact(imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ h C) O) Q) R) X).
Qed.
Lemma give G z t k b q d xs ds ys es
 (go:forall J f E u y,mv G J f->
 derives J(rawf(P(CostProgram.act f z)) Substitute[rn f k;u;rn f b;y])->
 derives J(old(P(CostProgram.act f z))(opcode_of t)[rn f(z 9);E;y;rn f q;rn f d])->
 derives J(formed(CostProgram.act f z)t(rn f q))->derives J(retraction(CostProgram.act f z)E u)->
 derives J(paid(CostProgram.act f z)(rn f xs)(rn f ds))->derives J(paid(CostProgram.act f z)(rn f ys)(rn f es))):
 derives G(action z t k b q d xs ds ys es).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;do 5 apply imp_intro;eapply(go _ _ (Var 2)(Var 1)(Var 0));
 [intros A h;do 5 apply under;apply ArithmeticBoundedQuantifierBlocks.push,h|do 4 apply under;apply here|do 3 apply under;apply here|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Ltac move_paid mv h:=let m:=fresh in pose proof(mv _ h) as m;unfold formed,rawf,old,new in m;
 rewrite ?action_ren,?ret_ren,?paid_ren,?setup_ren,?fact_rename in m;cbn[map rename_formula rename_term] in m;
 rewrite ?ArithmeticCallSyntax.pair_rename,?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in m;exact m.
