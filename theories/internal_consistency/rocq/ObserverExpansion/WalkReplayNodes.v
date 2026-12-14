From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkBodySpec.
From ObserverExpansion Require WalkPhysical.
From ObserverSubstitution Require Import ShiftResources ShiftLookup ShiftNodes.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticPairDeductions ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation app:=(binary TApp).
Lemma lambda G z k A b dom q d ys e E F u y (M:derives G(setup z))
 (C:derives G(rawf(P z) Substitute[k;u;lam A b;y]))(O:derives G(old(P z) Tree[z 9;E;y;pair_term dom q;unary CAbstraction d]))
 (fit:derives G(fits(P z)E F))(pol:derives G(policy(P z) k E F))(ac:derives G(accessible z F k ys))
 (h:derives G(action z true (Succ k)b q d ys e))
 (pay:derives G(Le(invoke Tree[z 9;F;lam A b;pair_term dom q;unary CAbstraction e])(z 6))):
 derives G(new(P z) Tree[z 9;F;lam A b;pair_term dom q;unary CAbstraction e]).
Proof. pose(m:=and_left _ _ _ M);eapply write_lam;[exact m|exact pay|].
 eapply WalkPhysical.lambda;[component m|component m|exact C|exact O|];intros J f w s mv shift cut obs.
 unfold new;rewrite fact_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename.
 pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_body mv M).
 eapply(use_action _ z' true);[exact md|move_body mv h|exact cut|exact obs| | |].
 - apply extend_fit;[move_body mv fit|]. pose(domfit:=old_field _ (P z) _ _ 3 O).
   assert(db:derives G(Le dom(z 8))) by
   (eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|eapply transitive;[exact domfit|component m]]).
   exact(mv _ db).
 - apply ShiftLookup.extend;[exact(and_left _ _ _ md)|move_body mv pol].
 - apply deeper_acc;[exact md|move_body mv ac].
Qed.
Lemma application G z k l r dom q d t mid ys e p E F u y (M:derives G(setup z))
 (C:derives G(rawf(P z) Substitute[k;u;app l r;y]))(O:derives G(old(P z) Tree[z 9;E;y;q;pair_term dom(pair_term d t)]))
 (fit:derives G(fits(P z)E F))(pol:derives G(policy(P z)k E F))(ac:derives G(accessible z F k ys))
 (hl:derives G(action z true k l (pair_term dom q)d ys e))(hr:derives G(action z false k r dom t mid p))
 (inc:derives G(included z mid ys))(pay:derives G(Le(invoke Tree[z 9;F;app l r;q;pair_term dom(pair_term e p)])(z 6))):
 derives G(new(P z) Tree[z 9;F;app l r;q;pair_term dom(pair_term e p)]).
Proof. pose(m:=and_left _ _ _ M);pose(acr:=earlier _ _ _ _ _ _ inc ac).
 eapply WalkPhysical.application;[component m|component m|exact C|exact O|];intros J f v s mv left right domain fn arg.
 unfold new;rewrite fact_rename;cbn [map rename_term];rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename.
 pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_body mv M).
 eapply(write_app _ (P z'));[exact(and_left _ _ _ md)| |exact(copy _ (P z') _ _ (and_left _ _ _ md) domain)| |].
 - pose proof(mv _ pay) as H;cbn[rename_formula] in H;rewrite ArithmeticCallSyntax.invoke_rename in H;cbn[map] in H;
   rewrite ArithmeticBinaryConstructors.binary_rename,!ArithmeticCallSyntax.pair_rename in H;exact H.
 - eapply(use_action _ z' true);[exact md|move_body mv hl|exact left|exact fn|move_body mv fit|move_body mv pol|move_body mv ac].
 - eapply(use_action _ z' false);[exact md|move_body mv hr|exact right|exact arg|move_body mv fit|move_body mv pol|move_body mv acr].
Qed.
Lemma cons G z k b q dom d t mid ys e p E F u y (M:derives G(setup z))
 (C:derives G(rawf(P z) Substitute[k;u;b;y]))(O:derives G(old(P z) Children[z 9;E;y;pair_term q dom;pair_term d t]))
 (fit:derives G(fits(P z)E F))(pol:derives G(policy(P z)k E F))(ac:derives G(accessible z F k ys))
 (hl:derives G(action z true k b q d ys e))(hr:derives G(action z false k b dom t mid p))(inc:derives G(included z mid ys))
 (pay:derives G(Le(invoke Children[z 9;F;b;pair_term q dom;pair_term e p])(z 6))):
 derives G(new(P z) Children[z 9;F;b;pair_term q dom;pair_term e p]).
Proof. pose(m:=and_left _ _ _ M);pose(parts:=WalkPhysical.list_parts _ _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) O).
 apply write_cons;[exact m|exact pay|eapply(use_action _ z true);[exact M|exact hl|exact C|exact(and_left _ _ _ parts)|exact fit|exact pol|exact ac]|
 eapply(use_action _ z false);[exact M|exact hr|exact C|exact(and_right _ _ _ parts)|exact fit|exact pol|exact(earlier _ _ _ _ _ _ inc ac)]].
Qed.
