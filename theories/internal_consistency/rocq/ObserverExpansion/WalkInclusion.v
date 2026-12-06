(** Completing a later sibling preserves every affordable earlier member. *)
From Stdlib Require Import List.
From ObserverExpansion Require Export WalkEnv.
From ObserverExpansion Require Rows.
From ObserverSubstitution Require Import ShiftResources.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Definition template (_:bool):=included(fun i=>Var(9+i))(Var 4)(Var 6).
Lemma at_row z t k b q d xs ds ys es e:WalkInduction.value template z(WalkProgram.row t k b q d xs ds ys es e)=included z xs ys.
Proof. unfold WalkInduction.value,template;rewrite inc_sub;reflexivity. Qed.
Lemma compose G z a b c (H:derives G(included z a b))(K:derives G(included z b c)):derives G(included z a c).
Proof. apply give_inc;intros J f q mv B X;eapply get_inc;[move_env mv K|exact B|eapply get_inc;[move_env mv H|exact B|exact X]]. Qed.
Lemma branches:WalkInduction.cases(setup Var)template.
Proof. intros op G z M kids ext guard head hs;rewrite setup_sub in M;change(derives G(setup z)) in M.
 destruct op;cbn [WalkProgram.output WalkProgram.children WalkInduction.values] in *;rewrite at_row;
 try solve[apply give_inc;intros;assumption].
 - apply give_inc;intros J f q mv B X;rewrite ArithmeticCallSyntax.pair_rename.
   assert(md:derives J(setup(CostProgram.act f z))) by (move_env mv M).
   eapply(Rows.tail_member _ _ (rename_term f(z 2))(Succ(rename_term f(z 3))) _ (rename_term f(z 8)));[component(and_left _ _ _ md)|component md| |exact X].
   cbn[Rows.fits];repeat split;first[exact tt|eapply transitive;[first[exact B|exact(mv _ (Rows.within _ _ _ _ _ 2 head))|exact(mv _ (Rows.within _ _ _ _ _ 4 head))]|component md]].
 - pose proof(fst hs) as h;rewrite at_row in h;exact h.
 - pose proof(fst hs) as r;pose proof(fst(snd hs)) as l;rewrite at_row in r,l;exact(compose _ _ _ _ _ r l).
 - pose proof(fst hs) as r;pose proof(fst(snd hs)) as l;rewrite at_row in r,l;exact(compose _ _ _ _ _ r l).
Qed.
Theorem grows G z t k b q d xs ds ys es e (M:derives G(setup z))(W:derives G(WalkView.globals z))
 (walk:derives G(ask(z 1)(z 0)(WalkProgram.row t k b q d xs ds ys es e))):derives G(included z xs ys).
Proof. rewrite <-(at_row z t k b q d xs ds ys es e);unfold WalkInduction.value.
 apply(WalkInduction.run _ z t [k;b;q;d;xs;ds;ys;es;e] template _ ltac:(intro;apply bounded_all,bounded_imp;apply fact_bounded) branches eq_refl W);
 [rewrite setup_sub;exact M|exact walk].
Qed.
