From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkReplayNodes.
From ObserverExpansion Require WalkVariables WalkInclusion Rows.
From ObserverSubstitution Require Import ShiftResources ShiftNodes ShiftLookup VariableWitness.
From PTSrk.FiniteObservations Require Import VariableCut.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticSubstitutionVariableValues
 ArithmeticLeastModelSubstitution ArithmeticHornModelSubstitution.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation var:=(unary TVar).
Definition index (above:bool) i:=if above then Succ i else i.
Definition guard (above:bool) k i:=if above then Le k i else Le(Succ i)k.
Lemma free G z above k c h i E F q d (M:derives G(setup z))(N:derives G(rawf(P z) Natural[c;index above i]))
 (D:derives G(rawf(P z) Natural[h;i]))(K:derives G(guard above k i))
 (O:derives G(old(P z) Tree[z 9;E;var h;q;d]))(fit:derives G(fits(P z)E F))(pol:derives G(policy(P z)k E F))
 (pay:derives G(Le(invoke Tree[z 9;F;var c;q;d])(z 6))):derives G(new(P z) Tree[z 9;F;var c;q;d]).
Proof. pose(m:=and_left _ _ _ M).
 pose(read:=VariableCut.read_variable _ _ _ _ _ _ _ _ _ _ _ ltac:(component m) ltac:(component m) D O).
 pose(line:=ShiftLookup.read _ _ _ _ _ _ _ pol read).
 eapply WalkVariables.variable;[exact M|exact N|exact O|exact fit| |eapply WalkVariables.var_proof;[component m|exact O]|exact pay].
 destruct above;[exact(imp_elim _ _ _ (and_right _ _ _ line) K)|exact(imp_elim _ _ _ (and_left _ _ _ line) K)].
Qed.
Lemma raw_above G z k c i E F u y q d (M:derives G(setup z))(N:derives G(rawf(P z) Natural[c;Succ i]))(K:derives G(Le k i))
 (C:derives G(rawf(P z) Substitute[k;u;var c;y]))(O:derives G(old(P z) Tree[z 9;E;y;q;d]))
 (fit:derives G(fits(P z)E F))(pol:derives G(policy(P z)k E F))(pay:derives G(Le(invoke Tree[z 9;F;var c;q;d])(z 6))):
 derives G(new(P z) Tree[z 9;F;var c;q;d]).
Proof. pose(m:=and_left _ _ _ M);eapply WalkVariables.predecessor;[component m|exact N|exact K|exact C|];intros J f j mv Y D.
 unfold new;rewrite fact_rename;cbn [map];rewrite ArithmeticArgumentPruning.unary_rename;pose(z':=CostProgram.act f z).
 eapply(free _ z' true);[move_body mv M|move_body mv N|exact D|exact(mv _ K)| |move_body mv fit|move_body mv pol|].
 - eapply change_subject;[exact Y|move_body mv O].
 - pose proof(mv _ pay) as p;cbn[rename_formula] in p;rewrite ArithmeticCallSyntax.invoke_rename in p;cbn[map] in p;rewrite ArithmeticArgumentPruning.unary_rename in p;exact p.
Qed.
Definition law z:=And(setup z)(WalkView.globals z).
Lemma law_at z:subst_formula z(law Var)=law z.
Proof. unfold law,WalkView.globals,WalkProgram.model;cbn[subst_formula];rewrite setup_sub,
 ArithmeticLeastModelSubstitution.least_subst,ArithmeticHornModelSubstitution.relative_operator_subst;reflexivity. Qed.
Lemma branches:WalkInduction.cases(law Var)template.
Proof. intros op G z init kids ext test hd hs;rewrite law_at in init;pose(M:=and_left _ _ _ init);pose(W:=and_right _ _ _ init).
 destruct op;cbn [WalkProgram.output WalkProgram.children WalkInduction.values] in *;rewrite at_row;
 apply give;intros J f E u y F mv C O fit pol ac.
 all:pose(z':=CostProgram.act f z);assert(md:derives J(setup z')) by (move_body mv M);
 pose(m:=and_left _ _ _ md).
 all:pose proof(mv _ hd) as head;unfold ask in head;rewrite fact_rename in head;cbn [row map fst snd rename_term] in head;
 rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename,?ArithmeticCallSyntax.pair_rename in head;
 rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename in C;
 rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticCallSyntax.pair_rename in O;
 rewrite ?ArithmeticCallSyntax.pair_rename in ac;
 rewrite ?ArithmeticArgumentPruning.unary_rename,?ArithmeticBinaryConstructors.binary_rename,?ArithmeticCallSyntax.pair_rename.
 all:match goal with |-derives _ (new _ (opcode_of ?t) [?a;?F;?b;?q;?e])=>
 assert(pay:derives J(Le(invoke (opcode_of t)[a;F;b;q;e])(z' 6))) by
 (eapply(headroom _ z' t);[exact md|exact head|exact O|exact fit]) end.
 - eapply WalkVariables.sort_copy;[exact md|exact C|exact O|exact pay].
 - pose(n:=fst ext);assert(N:derives J(rawf(P z') Natural[Var(f 1);Var(f 8)])) by (pose proof(mv _ n) as v;unfold ask in v;rewrite fact_rename in v;exact v).
   pose(eq:=ArithmeticSubstitutionVariableValues.below_value _ _ _ _ _ _ _ _ ltac:(component m) N (mv _ test) C).
   eapply(free _ z' false);[exact md|exact N|exact N|exact(mv _ test)|eapply change_subject;[exact eq|exact O]|exact fit|exact pol|exact pay].
 - pose(n:=fst ext);assert(N:derives J(rawf(P z') Natural[Var(f 1);Var(f 0)])) by (pose proof(mv _ n) as v;unfold ask in v;rewrite fact_rename in v;exact v).
   eapply WalkVariables.variable;[exact md|exact N|exact O|exact fit| |apply eq_reflexivity|exact pay].
   eapply get_acc;[exact ac|exact(Rows.within _ _ _ _ _ 2 head)|].
   eapply(Rows.head_member _ _ (z' 2)(Succ(z' 3)) _ (z' 8));[component m|component md|].
   cbn [Rows.fits];repeat split;first[exact tt|eapply transitive;[first[exact(Rows.within _ _ _ _ _ 4 head)|exact(Rows.within _ _ _ _ _ 2 head)]|component md]].
 - pose(n:=fst ext);assert(N:derives J(rawf(P z') Natural[Var(f 1);Succ(Var(f 8))])) by (pose proof(mv _ n) as v;unfold ask in v;rewrite fact_rename in v;exact v).
   eapply raw_above;[exact md|exact N|exact(mv _ test)|exact C|exact O|exact fit|exact pol|exact pay].
 - pose proof(fst hs) as h;rewrite at_row in h;
   eapply WalkReplayNodes.lambda;[exact md|exact C|exact O|exact fit|exact pol|exact ac|move_body mv h|exact pay].
 - pose proof(fst hs) as r;pose proof(fst(snd hs)) as l;rewrite at_row in r,l.
   pose(inc:=WalkInclusion.grows _ z true _ _ _ _ _ _ _ _ _ M W (fst(snd kids))).
   eapply WalkReplayNodes.application;[exact md|exact C|exact O|exact fit|exact pol|exact ac|move_body mv l|move_body mv r|move_body mv inc|exact pay].
 - eapply write_nil;[exact m|exact pay].
 - pose proof(fst hs) as r;pose proof(fst(snd hs)) as l;rewrite at_row in r,l.
   pose(inc:=WalkInclusion.grows _ z true _ _ _ _ _ _ _ _ _ M W (fst(snd kids))).
   eapply WalkReplayNodes.cons;[exact md|exact C|exact O|exact fit|exact pol|exact ac|move_body mv l|move_body mv r|move_body mv inc|exact pay].
Qed.
Theorem body G z t k b q d xs ds ys es e (M:derives G(setup z))(W:derives G(WalkView.globals z))
 (graph:derives G(ask(z 1)(z 0)(WalkProgram.row t k b q d xs ds ys es e))):derives G(action z t k b q d ys e).
Proof. rewrite <-(at_row z t k b q d xs ds ys es e);unfold WalkInduction.value;destruct t;
 apply(WalkInduction.run _ z _ [k;b;q;d;xs;ds;ys;es;e] _ _ small branches eq_refl W);first[rewrite law_at;apply and_intro;assumption|exact graph].
Qed.
Print Assumptions body.
