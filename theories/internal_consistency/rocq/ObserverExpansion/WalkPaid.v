From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkPaidSpec.
From ObserverExpansion Require WalkPhysical Rows OriginalApp TokenFlow BetaChildren.
From ObserverSubstitution Require Import ShiftResources VariableWitness.
From PTSrk.SelfConsistency Require Import ArithmeticSubstitutionVariableValues ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticArgumentPruning.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation cell:=(binary GExtend).
Lemma emit G z k c q d xs ds E u y (M:derives G(setup z))(N:derives G(rawf(P z) Natural[c;k]))
 (C:derives G(rawf(P z) Substitute[k;u;unary TVar c;y]))(O:derives G(old(P z) Tree[z 9;E;y;q;d]))
 (Q:derives G(formed z true q))(R:derives G(retraction z E u))(X:derives G(paid z xs ds))
 (xb:derives G(Le xs(z 8)))(db:derives G(Le ds(z 8))):derives G(paid z(pair_term q xs)(pair_term d ds)).
Proof. pose(m:=and_left _ _ _ M).
 pose(eq:=ArithmeticSubstitutionVariableValues.selected_value _ _ _ _ _ _ _ ltac:(component m) N C).
 pose(root:=pull _ _ _ _ _ _ R (VariableWitness.change_subject _ _ _ _ _ _ _ _ _ eq O)).
 assert(qb:derives G(Le q(z 8))) by (eapply transitive;[exact(old_field _ (P z) _ _ 3 O)|component m]).
 assert(pb:derives G(Le d(z 8))) by (eapply transitive;[exact(old_field _ (P z) _ _ 4 O)|component m]).
 apply and_intro;[eapply(Rows.cons_domain _ _ (z 2)(Succ(z 3)) _ (z 8));[component m|component M| |exact Q|exact(and_left _ _ _ X)]|
 eapply(Rows.cons_args _ _ (z 2)(Succ(z 3)) _ (z 8));[component m|component M| |exact(ShiftResources.copy _ (P z) _ _ m root)|exact(and_right _ _ _ X)]].
 all:cbn [Rows.fits];repeat split;first[exact tt|assumption|component M].
Qed.
Lemma lambda G z k A b dom q d xs ds ys es (M:derives G(setup z))
 (h:derives G(action z true (Succ k)b q d xs ds ys es)):
 derives G(action z true k (binary TLam A b)(pair_term dom q)(unary CAbstraction d)xs ds ys es).
Proof. apply give;intros J f E u y mv C O Q R X;rewrite ArithmeticBinaryConstructors.binary_rename in C;
 rewrite ArithmeticCallSyntax.pair_rename,ArithmeticArgumentPruning.unary_rename in O;rewrite ArithmeticCallSyntax.pair_rename in Q.
 pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_paid mv M).
 pose(m:=and_left _ _ _ md);pose(fields:=TokenFlow.lambda J (z' 6)(z' 2)(Succ(z' 3))(z' 7) _ (rn f dom)(rn f q) ltac:(component m) Q (eq_reflexivity _ _)).
 eapply WalkPhysical.lambda;[component m|component m|exact C|exact O|].
 intros J2 g w s push shift cut obs;rewrite paid_ren.
 eapply(use_action _ _ true);[move_paid push md| |exact cut|exact obs| | |move_paid push X].
 - assert(h1:derives J(action z' true (Succ(rn f k))(rn f b)(rn f q)(rn f d)(rn f xs)(rn f ds)(rn f ys)(rn f es))) by (move_paid mv h).
   move_paid push h1.
 - pose(t:=and_right _ _ _ fields);move_paid push t.
 - eapply deeper_pull;[move_paid push md|move_paid push R|exact shift].
Qed.
Lemma application G z k l r dom q d t xs ds mid ps ys es (M:derives G(setup z))
 (hr:derives G(action z false k r dom t xs ds mid ps))
 (hl:derives G(action z true k l (pair_term dom q)d mid ps ys es)):
 derives G(action z true k(binary TApp l r)q(pair_term dom(pair_term d t))xs ds ys es).
Proof. apply give;intros J f E u y mv C O Q R X;rewrite ArithmeticBinaryConstructors.binary_rename in C;rewrite !ArithmeticCallSyntax.pair_rename in O.
 pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_paid mv M).
 assert(r1:derives J(action z' false (rn f k)(rn f r)(rn f dom)(rn f t)(rn f xs)(rn f ds)(rn f mid)(rn f ps))) by (move_paid mv hr).
 assert(l1:derives J(action z' true (rn f k)(rn f l)(pair_term(rn f dom)(rn f q))(rn f d)(rn f mid)(rn f ps)(rn f ys)(rn f es))) by (move_paid mv hl).
 pose(m:=and_left _ _ _ md);eapply WalkPhysical.application;[component m|component m|exact C|exact O|].
 intros J2 g v s push left right dom0 fn arg;rewrite paid_ren;pose(z2:=CostProgram.act g z').
 assert(md2:derives J2(setup z2)) by (move_paid push md). pose(m2:=and_left _ _ _ md2).
 pose(domain:=ShiftResources.copy _ (P z2) _ _ m2 dom0).
 assert(aq:derives J2(formed z2 true (pair_term(rn g(rn f dom))(rn g(rn f q))))).
 { eapply OriginalApp.arrow;[component m2|move_paid push Q|exact domain|].
   apply price;[exact m2|cbn;lia|]. split;[apply field;eapply transitive;[exact(old_field _ (P z2) _ _ 3 fn)|component m2]|exact tt]. }
 eapply(use_action _ _ true);[exact md2|move_paid push l1|exact left|exact fn|exact aq|move_paid push R|].
 eapply(use_action _ _ false);[exact md2|move_paid push r1|exact right|exact arg|exact domain|move_paid push R|move_paid push X].
Qed.
Lemma cons G z k b q dom d t xs ds mid ps ys es (M:derives G(setup z))
 (hr:derives G(action z false k b dom t xs ds mid ps))(hl:derives G(action z true k b q d mid ps ys es)):
 derives G(action z false k b(pair_term q dom)(pair_term d t)xs ds ys es).
Proof. apply give;intros J f E u y mv C O Q R X;rewrite !ArithmeticCallSyntax.pair_rename in O;rewrite ArithmeticCallSyntax.pair_rename in Q.
 pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_paid mv M);pose(m:=and_left _ _ _ md).
 pose(kids:=WalkPhysical.list_parts _ _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) O).
 pose(parts:=BetaChildren.split_cons _ (P z') _ _ m Q).
 eapply(use_action _ _ true);[exact md|move_paid mv hl|exact C|exact(and_left _ _ _ kids)|exact(and_left _ _ _ parts)|exact R|].
 eapply(use_action _ _ false);[exact md|move_paid mv hr|exact C|exact(and_right _ _ _ kids)|exact(and_right _ _ _ parts)|exact R|exact X].
Qed.
Lemma branches:WalkInduction.cases (setup Var) template.
Proof. intros op G z m kids ext guard head hs. rewrite setup_sub in m;change (derives G(setup z)) in m.
 destruct op;cbn [WalkProgram.output WalkProgram.children WalkInduction.values] in *;rewrite at_row;
 try solve[apply give;intros;assumption].
 - apply give;intros J f E u y mv C O Q R X;rewrite ArithmeticArgumentPruning.unary_rename in C;rewrite !ArithmeticCallSyntax.pair_rename.
   pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_paid mv m).
   assert(N:derives G(rawf(P z) Natural[Var 1;Var 0])) by exact(fst ext).
   eapply emit;[exact md|move_paid mv N|exact C|exact O|exact Q|exact R|exact X| |].
   all:eapply transitive;[first[exact(mv _ (Rows.within _ _ _ _ _ 4 head))|exact(mv _ (Rows.within _ _ _ _ _ 5 head))]|component md].
 - pose proof(fst hs) as h;rewrite at_row in h;apply lambda;assumption.
 - pose proof(fst hs) as r;pose proof(fst(snd hs)) as l;rewrite at_row in r,l;eapply application;eassumption.
 - pose proof(fst hs) as r;pose proof(fst(snd hs)) as l;rewrite at_row in r,l;eapply cons;eassumption.
Qed.
Theorem operands G z t k b q d xs ds ys es e (M:derives G(setup z))(W:derives G(WalkView.globals z))
 (graph:derives G(ask(z 1)(z 0)(WalkProgram.row t k b q d xs ds ys es e))):
 derives G(action z t k b q d xs ds ys es).
Proof. rewrite <-(at_row _ _ _ _ _ _ _ _ _ _ e);unfold WalkInduction.value.
 destruct t;apply(WalkInduction.run _ z _ [k;b;q;d;xs;ds;ys;es;e] _ _ small branches eq_refl W);first[rewrite setup_sub;exact M|exact graph].
Qed.
Print Assumptions operands.
