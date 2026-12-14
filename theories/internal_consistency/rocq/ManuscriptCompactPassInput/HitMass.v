(** Measure the full wire when the recovered source Scope is in a large
    table. Only its literal address is charged to the incoming digit. *)
From ManuscriptCompactPassInput Require Import Measured.
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticSuccessorDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticSourceModelWitnesses
 ArithmeticTermNodesBounds ArithmeticTermNodesTotality ArithmeticTermNodesProgram ArithmeticWorkerBodySortSupport
 ArithmeticWorkerBodySortSeed ArithmeticWorkerBodySortCode ArithmeticParallelBetaCounts ArithmeticDigitBounds
 ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticRawExponentBudget ArithmeticBoundedTermNodes ArithmeticCallSyntax.
From ManuscriptFixedPass Require Import Measures MeasureViews PassMeasures.
From ManuscriptArithmeticPass Require Import DegreeProgram PassRows PassExistenceStep RawViews.
From ManuscriptCompactPassInput Require Import ScopePrice InputMass Recover.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Import ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation rn:=rename_term.
Local Abbreviation qn:=ArithmeticTermNodesProgram.query.
Local Abbreviation qs:=ArithmeticWorkerBodySortSupport.query.
Local Abbreviation cm:=ArithmeticTermNodesProgram.model.
Local Abbreviation sm:=ArithmeticWorkerBodySortSupport.model.
Local Abbreviation extl:=ArithmeticAdditionCancellation.extend_right.
Local Abbreviation extr:=ArithmeticDigitBounds.extend_left.
Definition key (a:env):=Le(invoke Scope[a 7;a 8])(a 13).
Lemma key_ren a f:rename_formula f(key a)=key(lift f a).
Proof. unfold key;cbn [rename_formula];rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition due (a:env):=Le(a 10)(Q(a 13)).
Lemma due_ren a f:rename_formula f(due a)=due(lift f a). Proof. reflexivity. Qed.
Lemma counted G a N S i (A:derives G(active true a))(M:derives G(models(account true a N S)))
 (I:derives G(initial(account true a N S)(source true a)i)):derives G(key a)->derives G(due a).
Proof.
 intro key_fits;pose(p:=account true a N S).
 pose(src:=and_left _ _ _(and_right _ _ _ A)).
 pose(measured:=PassMeasures.measured G p true(a 6)(a 8)(a 9)(a 10)(a 11)(a 12)i M ltac:(part A) I).
 pose(bound:=InputMass.bound _ _ _ _ _ ltac:(part M)(and_left _ _ _ I)).
 eapply(ArithmeticParallelBetaCounts.open_count _ _ _ _ _ _ (and_left _ _ _ measured));intros J f j mv j_bound nodes.
 pose(E:=lift f a).
 pose proof(mv _ A)as a';rewrite active_ren in a'.
 pose proof(mv _ M)as m';rewrite models_ren in m'.
 pose proof(mv _ (and_right _ _ _ measured))as sorts;rewrite ArithmeticWorkerBodySortSupport.fact_rename in sorts.
 assert(hj:derives J(Le j(source true E))).
 { eapply transitive;[exact j_bound|exact(mv _ bound)]. }
 change(derives J(ArithmeticTermNodesProgram.fact(rn f(p 4))(rn f(p 5))(rn f(target true a))j)) in nodes.
 change(derives J(ArithmeticWorkerBodySortSupport.fact(rn f(p 6))(rn f(p 7))(rn f(threshold true a))(rn f(target true a)))) in sorts.
 unfold threshold,source,target in sorts;cbn [rn] in sorts;rewrite !choose_ren in sorts.
 unfold target in nodes;rewrite choose_ren in nodes.
 pose proof(ArithmeticWorkerBodySortCode.bound J(E 4)(E 5)(rn f(p 4))(rn f(p 5))(rn f(p 6))(rn f(p 7))
 (threshold true E)(target true E)(E 7)j ltac:(apply and_intro;[part a'|apply and_intro;part m']) ltac:(part a')
 nodes sorts (ArithmeticAdditionOrder.right_monotone _ _ _ _ hj)) as h.
 rewrite due_ren;eapply transitive;[apply extl|];eapply transitive;[exact h|].
 assert(s:derives J(sc(E 13)(E 1)(E 7)(E 8))).
 { apply and_intro;[apply ArithmeticSuccessorDeductions.successor_monotone;pose proof(mv _ key_fits)as k;rewrite key_ren in k;exact k|exact(and_right _ _ _(and_left _ _ _(and_right _ _ _ a')))]. }
 exact(ScopePrice.priced _ _ _ _ _ _ s hj).
Qed.
Lemma priced G a N S (A:derives G(active true a))(cnt:derives G(cm(node_width a)N))(sorts:derives G(sm(sort_width true a)S)):
 derives G(key a)->derives G(due a).
Proof.
 intro key_fits;pose(p:=account true a N S).
 assert(M:derives G(models p)).
 { unfold models,p,account;cbn [nth];apply and_intro;[part A|apply and_intro;[part A|]].
   apply and_intro;[exact cnt|apply and_intro;[exact sorts|]].
   apply and_intro;[eapply transitive;[apply extl|apply extr]|apply and_intro;[eapply transitive;apply extr|]].
   apply and_intro;[eapply transitive;[apply extl|apply extr]|eapply transitive;apply extr]. }
 pose(seed:=ArithmeticWorkerBodySortSeed.seed G(a 0)(a 1)(sort_width true a)S(threshold true a)(source true a)(a 7)
 ltac:(part A) sorts(extl _ _ _)(extr _ _ _)ltac:(part A)).
 pose(count:=ArithmeticTermNodesTotality.total G(a 0)(a 1)(node_width a)N(a 7)(source true a)
 ltac:(part A) cnt(extl _ _ _)ltac:(part A)).
 eapply ex_elim;[exact count|].
 match goal with |-derives (?F::?ctx) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G F);pose(i:=here ctx F)end.
 unfold shift_formula;rewrite due_ren.
 pose proof(mv _ A)as A';rewrite active_ren in A'.
 pose proof(mv _ M)as M';rewrite models_ren in M'.
 eapply(counted _ _ (shift_term N)(shift_term S)(Var 0));[exact A'| | |pose proof(mv _ key_fits)as k;rewrite key_ren in k;exact k].
 { unfold models,map_env,p,account in M';cbn [nth] in M';rewrite node_width_ren,sort_width_ren in M';exact M'. }
 apply and_intro.
 - pose proof(and_right _ _ _(and_right _ _ _ i)) as h.
   match goal with |-derives ?J _=>change(derives J(ArithmeticTermNodesProgram.fact(shift_term(node_width a))(shift_term N)(shift_term(source true a))(Var 0)))in h end.
   unfold shift_term in h;rewrite node_width_ren in h;exact h.
 - pose proof(mv _ seed)as k;rewrite ArithmeticWorkerBodySortSupport.fact_rename,sort_width_ren in k;exact k.
Qed.
Lemma scoped G a (A:derives G(active true a))(K:derives G(key a)):derives G(due a).
Proof.
 eapply ex_elim;[exact(ArithmeticTermNodesProgram.exists_model G(node_width a))|].
 match goal with |-derives (?M::?J) _=>pose(mv:=ArithmeticSourceModelWitnesses.under_binder G M);pose(h:=here J M)end.
 unfold shift_formula;rewrite due_ren.
 pose proof(mv _ A)as i;rewrite active_ren in i;pose proof(mv _ K)as k;rewrite key_ren in k.
 eapply ex_elim;[exact(ArithmeticWorkerBodySortSupport.exists_model _ (sort_width true(lift Datatypes.S a)))|].
 match type of i with derives ?C _=>match goal with |-derives (?M::?J) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder C M);pose(h':=here J M)end end.
 unfold shift_formula;rewrite due_ren.
 pose proof(m _ i)as i';rewrite active_ren in i';pose proof(m _ k)as k';rewrite key_ren in k'.
 apply(priced _ _ (shift_term(Var 0))(Var 0) i');[| |exact k'].
 - pose proof(m _ (and_right _ _ _ h))as c;rewrite ArithmeticTermNodesProgram.model_rename in c.
   unfold shift_term in c;rewrite !node_width_ren in c;exact c.
 - unfold shift_term;rewrite <-sort_width_ren;exact(and_right _ _ _ h').
Qed.
