(** Price one wire of a scoped pass. Its own input code funds the output
    node count, so full terms and marks need no common mass estimate. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticTermNodesBounds ArithmeticTermNodesTotality ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortCode ArithmeticParallelBetaCounts ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticRawExponentBudget ArithmeticBoundedTermNodes ArithmeticCallSyntax.
From ManuscriptFixedPass Require Import Measures MeasureViews PassMeasures.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows PassExistenceStep RawViews.
From ManuscriptCompactPassInput Require Import ScopePrice InputMass Recover.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation qn:=ArithmeticTermNodesProgram.query.
Local Abbreviation qs:=ArithmeticWorkerBodySortSupport.query.
Local Abbreviation cm:=ArithmeticTermNodesProgram.model.
Local Abbreviation sm:=ArithmeticWorkerBodySortSupport.model.
Local Abbreviation extl:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation extr:=ArithmeticDigitBounds.extend_left.
Definition source tag (a:env):=choose tag(a 8)(a 9).
Definition target tag (a:env):=choose tag(a 10)(a 11).
Definition threshold tag (a:env):=Add(a 7)(source tag a).
Definition node_width (a:env):=Add(ArithmeticTermNodesBounds.limit(a 0))(Add(qn(a 2)(Exp(a 2)))(qn(a 4)(Exp(a 2)))).
Definition sort_width tag (a:env):=let K:=threshold tag a in Add(qs K K)(Add(qs K(a 2))(qs K(a 4))).
Definition active tag (a:env):=And(old(a 0)(a 1))(And(sc(a 0)(a 1)(a 7)(source tag a))
 (And(table(a 2)(a 4)(a 5)(a 3))(And(old(a 4)(a 5))(And(pass(a 2)(a 3)(a 6)(a 8)(a 9)(a 10)(a 11)(a 12))
 (sc(a 4)(a 5)(a 7)(target tag a)))))).
Lemma active_ren tag a f:rename_formula f(active tag a)=active tag(lift f a).
Proof. unfold active,source,target,lift;cbn [rename_formula];rewrite !Allocation.old_ren,!sc_ren,table_ren,pass_ren,!choose_ren;reflexivity. Qed.
Lemma node_width_ren a f:rn f(node_width a)=node_width(lift f a).
Proof. unfold node_width,qn;cbn [rn];rewrite ArithmeticTermNodesBounds.limit_rename,!ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Lemma sort_width_ren tag a f:rn f(sort_width tag a)=sort_width tag(lift f a).
Proof. unfold sort_width,qs,threshold,source;cbn [rn];rewrite !ArithmeticCallSyntax.invoke_rename;destruct tag;reflexivity. Qed.
Definition account tag (a:env) N S j:=nth j[a 2;a 3;a 4;a 5;node_width a;N;sort_width tag a;S;threshold tag a]Zero.
Definition bill tag (a:env):=Le(target tag a)(Q(a 0)).
Lemma bill_ren tag a f:rename_formula f(bill tag a)=bill tag(lift f a).
Proof. destruct tag;reflexivity. Qed.
Lemma counted G tag a N S i (A:derives G(active tag a))(M:derives G(models(account tag a N S)))
 (I:derives G(initial(account tag a N S)(source tag a)i)):derives G(bill tag a).
Proof.
 pose(p:=account tag a N S).
 pose(src:=and_left _ _ _(and_right _ _ _ A)).
 pose(measured:=PassMeasures.measured G p tag(a 6)(a 8)(a 9)(a 10)(a 11)(a 12)i M ltac:(part A) I).
 pose(bound:=InputMass.bound _ _ _ _ _ ltac:(part M)(and_left _ _ _ I)).
 eapply(ArithmeticParallelBetaCounts.open_count _ _ _ _ _ _ (and_left _ _ _ measured));intros J f j mv j_bound nodes.
 pose(E:=lift f a).
 pose proof(mv _ A)as a';rewrite active_ren in a'.
 pose proof(mv _ M)as m';rewrite models_ren in m'.
 pose proof(mv _ (and_right _ _ _ measured))as sorts;rewrite ArithmeticWorkerBodySortSupport.fact_rename in sorts.
 assert(hj:derives J(Le j(source tag E))).
 { eapply transitive;[exact j_bound|destruct tag;exact(mv _ bound)]. }
 change(derives J(ArithmeticTermNodesProgram.fact(rn f(p 4))(rn f(p 5))(rn f(target tag a))j)) in nodes.
 change(derives J(ArithmeticWorkerBodySortSupport.fact(rn f(p 6))(rn f(p 7))(rn f(threshold tag a))(rn f(target tag a)))) in sorts.
 unfold threshold,source,target in sorts;cbn [rn] in sorts;rewrite !choose_ren in sorts.
 unfold target in nodes;rewrite choose_ren in nodes.
 pose proof(ArithmeticWorkerBodySortCode.bound J(E 4)(E 5)(rn f(p 4))(rn f(p 5))(rn f(p 6))(rn f(p 7))
 (threshold tag E)(target tag E)(E 7)j ltac:(apply and_intro;[part a'|apply and_intro;part m']) ltac:(part a')
 nodes sorts (ArithmeticAdditionOrder.right_monotone _ _ _ _ hj)) as h.
 rewrite bill_ren;eapply transitive;[apply extl|];eapply transitive;[exact h|].
 exact(ScopePrice.priced _ _ _ _ _ _ ltac:(part a') hj).
Qed.
Lemma priced G tag a N S (A:derives G(active tag a))(cnt:derives G(cm(node_width a)N))(sorts:derives G(sm(sort_width tag a)S)):
 derives G(bill tag a).
Proof.
 pose(p:=account tag a N S).
 assert(M:derives G(models p)).
 { unfold models,p,account;cbn [nth];apply and_intro;[part A|apply and_intro;[part A|]].
   apply and_intro;[exact cnt|apply and_intro;[exact sorts|]].
   apply and_intro;[eapply transitive;[apply extl|apply extr]|apply and_intro;[eapply transitive;apply extr|]].
   apply and_intro;[eapply transitive;[apply extl|apply extr]|eapply transitive;apply extr]. }
 pose(seed:=ArithmeticWorkerBodySortSeed.seed G(a 0)(a 1)(sort_width tag a)S(threshold tag a)(source tag a)(a 7)
 ltac:(part A) sorts(extl _ _ _)(extr _ _ _)ltac:(part A)).
 pose(count:=ArithmeticTermNodesTotality.total G(a 0)(a 1)(node_width a)N(a 7)(source tag a)
 ltac:(part A) cnt(extl _ _ _)ltac:(part A)).
 eapply ex_elim;[exact count|].
 match goal with |-derives (?F::?ctx) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);pose(i:=here ctx F)end.
 unfold shift_formula;rewrite bill_ren.
 pose proof(mv _ A)as A';rewrite active_ren in A'.
 pose proof(mv _ M)as M';rewrite models_ren in M'.
 eapply(counted _ tag _ (shift_term N)(shift_term S)(Var 0));[exact A'| |].
 { unfold models,map_env,p,account in M';cbn [nth] in M';rewrite node_width_ren,sort_width_ren in M';destruct tag;exact M'. }
 apply and_intro.
 - pose proof(and_right _ _ _(and_right _ _ _ i)) as h.
   match goal with |-derives ?J _=>change(derives J(ArithmeticTermNodesProgram.fact(shift_term(node_width a))(shift_term N)(shift_term(source tag a))(Var 0)))in h end.
   unfold shift_term in h;rewrite node_width_ren in h;destruct tag;exact h.
 - pose proof(mv _ seed)as k;rewrite ArithmeticWorkerBodySortSupport.fact_rename,sort_width_ren in k;destruct tag;exact k.
Qed.
