From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkDescent.
From ObserverExpansion Require Traversal.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticPairDeductions
 ArithmeticArgumentPruning ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Ltac open_obs flag G z M O:=
 pose proof(Traversal.invert G flag _ _ _ _ _ _ _ _ _ _ ltac:(component M) O) as data0;
 unfold Traversal.children in data0;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact data0];
 unfold ArithmeticQuantifierBlocks.raise;walk_rewrite;
 match goal with |-derives (?mat::?ctx) _=>pose(mv:=Rows.under_block 3 G (z 0) mat);pose(data:=here ctx mat) end.
Lemma lam_case G z k a E u w A b x y q d i xs ds (M:reserve G z)(I:derives G(past z d))
 (C:derives G(raw z Substitute[k;u;lam A b;lam x y]))(B:derives G(raw z Substitute[Succ k;w;b;y]))
 (O:derives G(source z Tree[a;E;lam x y;q;d]))(S:derives G(start z i d xs ds)):
 derives G(result z true k (lam A b) q d i xs ds).
Proof. open_obs true G z M O.
 pose(eqQ:=and_left _ _ _ data);pose(rest:=and_right _ _ _ data);pose(eqD:=and_left _ _ _ rest);
 pose(lt:=and_left _ _ _ (and_right _ _ _ rest));pose(body:=and_right _ _ _ (and_right _ _ _ rest)).
 pose(f:=fun j:nat=>3+j);pose(z':=CostProgram.act f z).
 assert(md:reserve _ z') by (move_walk mv M).
 assert(pr:derives _ (past z' (rn f d))) by (move_walk mv I).
 assert(cut:derives _ (raw z' Substitute [Succ(rn f k);rn f w;rn f b;rn f y])) by (move_walk mv B).
 assert(st:derives _ (start z' (rn f i)(unary CAbstraction(Var 0))(rn f xs)(rn f ds))) by
 (eapply start_d;[apply symmetry;exact eqD|move_walk mv S]).
 pose(s:=initial_child _ _ _ _ _ _ _ st (ArithmeticPairDeductions.right_bound _ (atom CAbstraction)(Var 0))).
 pose(res:=child _ _ true _ _ _ _ _ _ _ _ _ _ _ _ md pr lt body cut s).
 eapply result_q;[exact eqQ|eapply result_d;[exact eqD|]]. eapply use_result;[exact res|];intros J g ys es e push pt;walk_rewrite.
 eapply WalkJoin.lambda;[move_walk push md|move_walk push st|exact pt|].
 assert(kfit:derives G(Le k(z 7))) by exact(original_field _ _ _ _ 0 M C).
 assert(Afit:derives G(Le A(z 7))) by (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|
 eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(original_field _ _ _ _ 2 M C)]]).
 assert(bfit:derives G(Le b(z 7))) by exact(original_field _ _ _ _ 2 M B).
 assert(qfit:derives _ (Le(Var 1)(z' 7))) by exact(old_field _ _ _ _ 3 md body).
 assert(dfit:derives _ (Le(Var 0)(z' 7))) by exact(old_field _ _ _ _ 4 md body).
 match type of qfit with derives ?ctx _=>assert(dom:derives ctx (Le(Var 2)(z' 7))) end.
 { eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|].
   eapply transitive;[eapply right_equality;[exact eqQ|apply reflexive]|exact(mv _ (old_field _ _ _ _ 3 M O))]. }
 cbn [Rows.fits];repeat split;first [exact tt|exact(push _ (mv _ kfit))|exact(push _ (mv _ Afit))|exact(push _ (mv _ bfit))|
 exact(push _ dom)|exact(push _ qfit)|exact(push _ dfit)].
Qed.
Lemma app_case G z k a E u l r x y q d i xs ds (M:reserve G z)(I:derives G(past z d))
 (L:derives G(raw z Substitute[k;u;l;x]))(B:derives G(raw z Substitute[k;u;r;y]))
 (O:derives G(source z Tree[a;E;app x y;q;d]))(S:derives G(start z i d xs ds)):
 derives G(result z true k (app l r) q d i xs ds).
Proof. open_obs false G z M O.
 pose(eqD:=and_left _ _ _ data). pose(kids:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ data))).
 pose(dom:=and_left _ _ _ kids);pose(fn:=and_left _ _ _ (and_right _ _ _ kids));pose(arg:=and_right _ _ _ (and_right _ _ _ kids)).
 pose(f:=fun j:nat=>3+j);pose(z':=CostProgram.act f z). assert(md:reserve _ z') by (move_walk mv M).
 eapply result_d;[exact eqD|]. eapply (child_trans _ z' true _ _ _ _ _ _ (rn f u) _ _ (Var 2) _ (Var 1)(Var 0)).
 - exact md.
 - move_walk mv I.
 - exact eqD.
 - eapply start_d;[apply symmetry;exact eqD|move_walk mv S].
 - exact arg.
 - exact fn.
 - move_walk mv B.
 - move_walk mv L.
 - cbn [Rows.fits];repeat split;first[exact tt|exact(mv _ (original_field _ _ _ _ 0 M L))|
   exact(mv _ (original_field _ _ _ _ 2 M L))|exact(mv _ (original_field _ _ _ _ 2 M B))|exact(old_field _ _ _ _ 0 md dom)|
   exact(mv _ (old_field _ _ _ _ 3 M O))|exact(old_field _ _ _ _ 4 md fn)|exact(old_field _ _ _ _ 4 md arg)].
Qed.
