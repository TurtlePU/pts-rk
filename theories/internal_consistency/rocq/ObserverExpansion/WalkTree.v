From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkNodes.
From PTSrk.SelfConsistency Require Import ArithmeticCallBounds ArithmeticHornCases ArithmeticHornProofs ArithmeticClauseArguments
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticCallSyntax ArithmeticFactTransport
 ArithmeticPairDeductions ArithmeticPairSquaring ArithmeticNumeralDeductions ArithmeticTreeDeductions ArithmeticBinaryConstructors.
From PTSrk.FiniteObservations Require Import ObservationProgram ObservationCases.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticHornProofs.ArithmeticHornProofs ArithmeticHornCases.ArithmeticHornCases ArithmeticGroundHornSyntax.ArithmeticGroundHornSyntax
 ArithmeticClauseArguments.ArithmeticClauseArguments.
Local Abbreviation rn:=rename_term.
Lemma floor G z a E u q d (M:reserve G z)(O:derives G(source z Tree[a;E;u;q;d])):
 derives G(And(Le(Succ Zero)d)(Le(atom CVar)(ArithmeticPairSquaring.square d))).
Proof. assert(five:derives G(Le(numeral 5)d)).
 { eapply ObservationProgram.inversion;[component M|exact O|]. cbn [ObservationProgram.heads ArithmeticRelativeHornCases.branches];
 repeat split;unfold ArithmeticRelativeHornCases.branch,ArithmeticQuantifierBlocks.raise;cbn[rename_formula].
 all:eapply right_equality;[read_field 4|].
 all:first[apply(ArithmeticNumeralDeductions.order 20 5);lia|apply(ArithmeticNumeralDeductions.order 21 5);lia|
 eapply transitive;[apply(ArithmeticNumeralDeductions.order 32 5);lia|apply ArithmeticPairDeductions.tag_bound]]. }
 apply and_intro;[eapply transitive;[apply(ArithmeticNumeralDeductions.order 5 1);lia|exact five]|].
 eapply transitive;[|apply ArithmeticPairSquaring.monotone,five]. eapply right_equality;[apply symmetry;apply(ArithmeticNumeralDeductions.multiply 5 5)|apply(ArithmeticNumeralDeductions.order 25 21);lia].
Qed.
Lemma product G z a E A b q d (M:reserve G z)(O:derives G(source z Tree[a;E;binary TPi A b;q;d])): derives G Bot.
Proof. eapply ObservationProgram.inversion;[component M|exact O|];cbn [ObservationProgram.heads ArithmeticRelativeHornCases.branches];
 repeat split;unfold ArithmeticRelativeHornCases.branch. all:eapply ArithmeticTreeDeductions.unary_distinct;[|read_field 2];discriminate. Qed.
Lemma canonical G z k a E u b y q d i xs ds k' u' b' y'
 (O:derives G(source z Tree[a;E;y;q;d]))(C:derives G(raw z Substitute[k;u;b;y]))
 (ek:derives G(Eq k' k))(eu:derives G(Eq u' u))(eb:derives G(Eq b' b))(ey:derives G(Eq y' y))
 (go:derives G(source z Tree[a;E;y';q;d])->derives G(raw z Substitute[k';u';b';y'])->derives G(result z true k' b' q d i xs ds)):
 derives G(result z true k b q d i xs ds).
Proof. eapply result_k;[exact ek|eapply result_b;[exact eb|apply go]].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a;E;y;q;d]);[|exact O];repeat split;first[apply eq_reflexivity|apply symmetry;exact ey|exact tt].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [k;u;b;y]);[|exact C];repeat split;first[apply symmetry;assumption|exact tt].
Qed.
Local Ltac original_fields c:=
 let h:=eval cbv beta iota delta [subst_sort subst_below subst_selected subst_above subst_binder subst_application make head] in (head c) in
 lazymatch h with invoke Substitute ?fs=>constr:(fs) end.
Local Ltac raw_prem n opcode fields:=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?c ?R ?w ?call=>
 exact (ArithmeticClauseArguments.premise _ c R w call n opcode fields ltac:(cbn;lia) eq_refl (here _ _)) end end.
Local Ltac comparison:=
 lazymatch goal with |-derives (?mat::_) _=>lazymatch mat with matrix ?c ?R ?w ?call=>
 exact(and_left _ _ _ (ArithmeticClauseArguments.tests _ c R w call (here _ _))) end end.
Theorem step G z k a E u b y q d i xs ds (M:reserve G z)(I:derives G(past z d))
 (O:derives G(source z Tree[a;E;y;q;d]))(C:derives G(raw z Substitute[k;u;b;y]))(S0:derives G(start z i d xs ds)):
 derives G(result z true k b q d i xs ds).
Proof. eapply checker;[|component M|exact(and_left _ _ _ C)|exact(and_right _ _ _ C)].
 change(branches [subst_sort;subst_below;subst_selected;subst_above;subst_binder TPi;subst_binder TLam;subst_application]
 G(z 4)(z 2)(Succ(z 4))(invoke Substitute[k;u;b;y])(result z true k b q d i xs ds)).
 cbn [branches];repeat split;unfold branch.
 all:match goal with |-derives (?mat::ArithmeticBoundedQuantifierBlocks.context ?n ?v ?ctx) _=>
 pose(mv:=Rows.under_block n ctx v mat);lazymatch mat with matrix ?c ?R ?w (invoke Substitute ?us)=>
 let fs:=original_fields c in
 pose proof(argument _ c R w Substitute fs us 0 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as ek;
 pose proof(argument _ c R w Substitute fs us 1 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eu;
 pose proof(argument _ c R w Substitute fs us 2 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as eb;
 pose proof(argument _ c R w Substitute fs us 3 eq_refl (here (ArithmeticBoundedQuantifierBlocks.context n v ctx) mat)) as ey end end.
 all:unfold ArithmeticQuantifierBlocks.raise;walk_rewrite;
 eapply canonical;[move_walk mv O|move_walk mv C|exact ek|exact eu|exact eb|exact ey|intros obs cut].
 all:match type of cut with derives _ (raw ?z' _ _)=>assert(md:reserve _ z') by (move_walk mv M) end.
 - eapply(WalkSteps.literal _ _ WalkProgram.sort _ _ _ _ _ _ _ Zero);[exact md|move_walk mv S0|cbn;auto| |exact tt|apply eq_reflexivity].
   cbn [Rows.fits];repeat split;first[exact tt|apply zero|exact(original_field _ _ _ _ 0 md cut)|exact(old_field _ _ _ _ 3 md obs)|exact(old_field _ _ _ _ 4 md obs)|
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|exact(original_field _ _ _ _ 2 md cut)]].
 - match type of cut with derives ?J(raw ?z' _ _)=>assert(N:derives J(raw z' Natural[Var 2;Var 3])) by raw_prem 1 Natural [Var 2;Var 3] end.
   eapply(WalkSteps.literal _ _ below _ _ _ _ _ _ _ (Var 3));[exact md|move_walk mv S0|cbn;auto| |exact(N,tt)|comparison].
   cbn [Rows.fits];repeat split;first [exact tt|exact(original_field _ _ _ _ 0 md cut)|exact(original_field _ _ _ _ 0 md N)|
   exact(original_field _ _ _ _ 1 md N)|exact(old_field _ _ _ _ 3 md obs)|exact(old_field _ _ _ _ 4 md obs)].
 - match type of cut with derives ?J(raw ?z' _ _)=>assert(N:derives J(raw z' Natural[Var 2;Var 0])) by raw_prem 1 Natural [Var 2;Var 0] end.
   pose(p:=floor _ _ _ _ _ _ _ md obs). eapply emit;[exact md|move_walk mv S0| |exact N|exact(and_left _ _ _ p)|exact(and_right _ _ _ p)].
   cbn [Rows.fits];repeat split;first[exact tt|exact(original_field _ _ _ _ 0 md cut)|exact(original_field _ _ _ _ 0 md N)|exact(old_field _ _ _ _ 3 md obs)|exact(old_field _ _ _ _ 4 md obs)].
 - match type of cut with derives ?J(raw ?z' _ _)=>assert(N:derives J(raw z' Natural[Var 2;Succ(Var 4)])) by raw_prem 1 Natural [Var 2;Succ(Var 4)];
   assert(D:derives J(raw z' Natural[Var 3;Var 4])) by raw_prem 2 Natural [Var 3;Var 4] end.
   eapply(WalkSteps.literal _ _ above _ _ _ _ _ _ _ (Var 4));[exact md|move_walk mv S0|cbn;auto| |exact(N,tt)|comparison].
   cbn [Rows.fits];repeat split;first[exact tt|exact(original_field _ _ _ _ 0 md cut)|exact(original_field _ _ _ _ 0 md N)|
   exact(original_field _ _ _ _ 1 md D)|exact(old_field _ _ _ _ 3 md obs)|exact(old_field _ _ _ _ 4 md obs)].
 - apply false_elim;eapply product;[exact md|exact obs].
 - eapply lam_case;[exact md|move_walk mv I|exact cut|raw_prem 2 Substitute [Succ(Var 0);Var 6;Var 3;Var 5]|exact obs|move_walk mv S0].
 - eapply app_case;[exact md|move_walk mv I|raw_prem 0 Substitute [Var 0;Var 1;Var 2;Var 4]|raw_prem 1 Substitute [Var 0;Var 1;Var 3;Var 5]|exact obs|move_walk mv S0].
Qed.
Print Assumptions step.
