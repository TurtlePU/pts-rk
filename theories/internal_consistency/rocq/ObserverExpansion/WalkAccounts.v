(** Four input counters, three output counters. All are bounded by the same
    cost-call width and remain separate from any finite-set capacity. *)
From Stdlib Require Import List Lia.
From ObserverExpansion Require Export WalkCostViews.
From PTSrk.SelfConsistency Require Import ArithmeticWitnessAssignments.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term.
Definition cost U K b q d p k:=ask K U(wt b q d p k).
Lemma cost_sub U K b q d p k f:subst_formula f(cost U K b q d p k)=cost(subst_term f U)(subst_term f K)b(subst_term f q)(subst_term f d)(subst_term f p)(subst_term f k).
Proof. unfold cost,ask,wt;cbn [fst snd];rewrite fact_subst;reflexivity. Qed.
Lemma cost_ren U K b q d p k f:rename_formula f(cost U K b q d p k)=cost(rn f U)(rn f K)b(rn f q)(rn f d)(rn f p)(rn f k).
Proof. unfold cost,ask,wt;cbn [fst snd];rewrite fact_rename;reflexivity. Qed.
Definition account U K b q e ys es p k m j h l v:=And(cost U K b q e p h)
 (And(cost U K false ys es l v)(And(Le h k)(And(Le l(Add m k))(Le v(Add j k))))).
Definition out U K b q e ys es p k m j:=exists_block 3 U(account(up 3 U)(up 3 K)b(up 3 q)(up 3 e)(up 3 ys)(up 3 es)
 (up 3 p)(up 3 k)(up 3 m)(up 3 j)(Var 0)(Var 1)(Var 2)).
Definition fn U K b q d xs ds ys es e:=alls 4 U
 (Imp(cost(up 4 U)(up 4 K)b(up 4 q)(up 4 d)(Var 0)(Var 1))
 (Imp(cost(up 4 U)(up 4 K)false(up 4 xs)(up 4 ds)(Var 2)(Var 3))
 (out(up 4 U)(up 4 K)b(up 4 q)(up 4 e)(up 4 ys)(up 4 es)(Var 0)(Var 1)(Var 2)(Var 3)))).
Lemma out_sub U K b q e ys es p k m j f:subst_formula f(out U K b q e ys es p k m j)=
 out(subst_term f U)(subst_term f K)b(subst_term f q)(subst_term f e)(subst_term f ys)(subst_term f es)
 (subst_term f p)(subst_term f k)(subst_term f m)(subst_term f j).
Proof. unfold out;rewrite ArithmeticGroundHornSyntax.block_subst;unfold account;cbn [subst_formula];
 rewrite !cost_sub;cbn [subst_term];rewrite !ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma out_ren U K b q e ys es p k m j f:rename_formula f(out U K b q e ys es p k m j)=
 out(rn f U)(rn f K)b(rn f q)(rn f e)(rn f ys)(rn f es)(rn f p)(rn f k)(rn f m)(rn f j).
Proof. unfold out;rewrite ArithmeticBoundedClauseSyntax.block_rename;unfold account;cbn [rename_formula];
 rewrite !cost_ren;cbn [rename_term];rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma fn_sub U K b q d xs ds ys es e f:subst_formula f(fn U K b q d xs ds ys es e)=
 fn(subst_term f U)(subst_term f K)b(subst_term f q)(subst_term f d)(subst_term f xs)(subst_term f ds)
 (subst_term f ys)(subst_term f es)(subst_term f e).
Proof. unfold fn;rewrite ArithmeticUniversalBlocks.block_subst;cbn [subst_formula];rewrite !cost_sub,out_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma fn_ren U K b q d xs ds ys es e f:rename_formula f(fn U K b q d xs ds ys es e)=
 fn(rn f U)(rn f K)b(rn f q)(rn f d)(rn f xs)(rn f ds)(rn f ys)(rn f es)(rn f e).
Proof. unfold fn;rewrite ArithmeticBoundedClauseSyntax.all_block_rename;cbn [rename_formula];rewrite !cost_ren,out_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma fn_small U K b q d xs ds ys es e:bounded(fn U K b q d xs ds ys es e).
Proof. apply alls_bounded,bounded_imp;[apply fact_bounded|apply bounded_imp;[apply fact_bounded|]].
 apply exists_bounded;unfold account;repeat first[apply bounded_and|apply fact_bounded|constructor]. Qed.
Lemma receive G U K b q d xs ds ys es e p k m j (H:derives G(fn U K b q d xs ds ys es e))
 (A:derives G(cost U K b q d p k))(B:derives G(cost U K false xs ds m j)):derives G(out U K b q e ys es p k m j).
Proof. pose (a:=regs[p;k;m;j]);assert(Bd:forall i,i<4->derives G(Le(a i)U)) by
 (intros [|[|[|[|i]]]] l;try lia;first[exact(within _ _ _ _ _ 2 A)|exact(within _ _ _ _ _ 3 A)|exact(within _ _ _ _ _ 2 B)|exact(within _ _ _ _ _ 3 B)]).
 pose proof(ArithmeticUniversalBlocks.assigned 4 G U _ a Bd H) as P;cbn [subst_formula] in P;
 rewrite !cost_sub,out_sub,!ArithmeticLocalAssignments.assign_up in P;exact(imp_elim _ _ _ (imp_elim _ _ _ P A) B). Qed.
Lemma start G U K b q d xs ds ys es e
 (use:forall J f p k m j,mv G J f->derives J(cost(rn f U)(rn f K)b(rn f q)(rn f d)p k)->
 derives J(cost(rn f U)(rn f K)false(rn f xs)(rn f ds)m j)->
 derives J(out(rn f U)(rn f K)b(rn f q)(rn f e)(rn f ys)(rn f es)p k m j)):derives G(fn U K b q d xs ds ys es e).
Proof. apply introduce,imp_intro,imp_intro;apply(use _ (fun i=>4+i)(Var 0)(Var 1)(Var 2)(Var 3));[intros A P;do 2 apply under;apply push,P|apply under,here|apply here]. Qed.
Lemma pack G U K b q e ys es p k m j h l v (H:derives G(cost U K b q e p h))(B:derives G(cost U K false ys es l v))
 (small:derives G(Le h k))(mass:derives G(Le l(Add m k)))(sum:derives G(Le v(Add j k))):
 derives G(out U K b q e ys es p k m j).
Proof. eapply(ArithmeticWitnessAssignments.witnesses G 3 U _ (regs[h;l;v])).
 - intros [|[|[|i]]] z;try lia;first[exact(within _ _ _ _ _ 3 H)|exact(within _ _ _ _ _ 2 B)|exact(within _ _ _ _ _ 3 B)].
 - unfold account;cbn [subst_formula];rewrite !cost_sub;cbn [subst_term];rewrite !ArithmeticLocalAssignments.assign_up;
 apply and_intro;[exact H|apply and_intro;[exact B|apply and_intro;[exact small|apply and_intro;assumption]]].
Qed.
Lemma open_out G U K b q e ys es p k m j Z (P:derives G(out U K b q e ys es p k m j))
 (use:forall J f h l v,mv G J f->derives J(cost(rn f U)(rn f K)b(rn f q)(rn f e)(rn f p)h)->
 derives J(cost(rn f U)(rn f K)false(rn f ys)(rn f es)l v)->derives J(Le h(rn f k))->
 derives J(Le l(Add(rn f m)(rn f k)))->derives J(Le v(Add(rn f j)(rn f k)))->derives J(rename_formula f Z)):derives G Z.
Proof. eapply(eliminate 3);[|exact P].
 match goal with |-derives (?A::?T) _=>pose proof(here T A) as C end.
 pose proof(and_right _ _ _ C) as tail;pose proof(and_right _ _ _ tail) as bounds;pose proof(and_right _ _ _ bounds) as bank.
 apply(use _ (fun i=>3+i)(Var 0)(Var 1)(Var 2));[intros A D;apply under,push,D|exact(and_left _ _ _ C)|
 exact(and_left _ _ _ tail)|exact(and_left _ _ _ bounds)|exact(and_left _ _ _ bank)|exact(and_right _ _ _ bank)].
Qed.
