(** Move each saved endpoint with its own proof and height to the common
    replay tables, retaining the numerical price of its source proof. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationOperator Require Side Carriers Tiles Staged.
From ManuscriptFormationGraph Require CutCollect CutState MeasuredRow GraftBudget.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticModelCarrier ArithmeticIteratedEnvironmentBounds.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition limit_height:=ArithmeticTermTowerBounds.height(GraftBudget.limit(Var 0)(Var 1)).
Definition raw z:=it (limit_height+256) z.
Definition dim z:=Workspace.price(raw z).
Definition inner z:=ArithmeticFiniteSetActions.capacity(Succ(dim z)).
Definition bill z:=ArithmeticScopeCarrier.scope_limit(inner z).
Definition regs z S H i:=nth i[Zero;Zero;Zero;dim z;H;raw z;S;z;z]Zero.
Definition ready e:=CutCollect.available e.
Lemma smaller G z:le G z(raw z).
Proof. apply ArithmeticTermTowerBounds.increasing. Qed.
Lemma fees G z:le G(bill z)(it 640 z).
Proof.
 set(s:=fun _:nat=>dim z).
 change (bill z) with (subst_term s(ArithmeticScopeCarrier.scope_limit(ArithmeticFiniteSetActions.capacity(Succ(Var 0))))).
 eapply transitive;[apply (ArithmeticTermTowerBounds.expression_bound _ G s (dim z));intros;apply reflexive|].
 unfold dim,Workspace.price,raw;rewrite <-!ArithmeticTermTowerBounds.iterate_add.
 apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
Qed.
Lemma models G z S H (raw0:derives G(model(raw z)S(Succ(raw z))))(height:derives G(Depth.model(dim z)H)):
 derives G(ready(regs z S H)).
Proof.
 apply and_intro;[exact raw0|apply and_intro;[exact height|]].
 apply and_intro;[apply ArithmeticTermTowerBounds.height_monotone;lia|].
 apply and_intro;[apply reflexive|apply and_intro;[apply smaller|]].
 pose(v:=fun i=>match i with 0=>Workspace.price z|_=>z end).
 assert(fit:Workspace.small G v(Workspace.price z))by(intros [|i];[apply reflexive|apply ArithmeticTermTowerBounds.increasing]).
 change (le G(subst_term v(GraftBudget.limit(Var 0)(Var 1)))(raw z)).
 unfold raw;rewrite ArithmeticTermTowerBounds.iterate_add;exact(ArithmeticTermTowerBounds.expression_bound _ _ _ _ fit).
Qed.

Definition inputs G (e:env) z:=(le G z(e 7)*le G z(e 5)*le G z(e 3))%type.
Lemma grow_inputs G J f e z (m:mv G J f)(i:inputs G e z):inputs J(act f e)(rn f z).
Proof. destruct i as [[a b] c];exact((m _ a,m _ b),m _ c). Qed.
Theorem bring G e z j c s (tab:derives G(ready e))(inc:inputs G e z)
 (cs:le G c s)(cap:le G s(e 5))(old:derives G(Side.saved z j c)):
 derives G(CutState.answer e j s).
Proof.
 eapply(Side.open_frame _ _ _ _ _ old);intros J f m inner' floor has;rewrite CutState.answer_ren.
 eapply(Side.read _ _ _ _ _ has);intros L g u a fits data0;rewrite CutState.answer_ren.
 pose proof(m _ tab)as T;rewrite CutCollect.available_ren in T;pose proof(u _ T)as V;rewrite CutCollect.available_ren in V.
 pose(I:=grow_inputs _ _ _ _ _ u(grow_inputs _ _ _ _ _ m inc)).
 pose proof(u _ (ArithmeticScopeCarrier.carrier_bound _ _ _ floor))as known.
 pose(raw0:=and_left _ _ _ data0);pose(dim0:=and_left _ _ _(and_right _ _ _ data0)).
 pose(child:=and_right _ _ _(and_right _ _ _ data0)).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ child);intros K l p h v row dep bound;rewrite CutState.answer_ren.
 pose proof(v _ V)as dest;rewrite CutCollect.available_ren in dest.
 pose proof(v _ raw0)as src;rewrite model_rename in src.
 pose proof(v _ dim0)as depth;rewrite Depth.model_ren in depth.
 pose(ws:=v _ (transitive _ _ _ _ (fits 0 ltac:(lia))known)).
 pose(vs:=v _ (transitive _ _ _ _ (fits 2 ltac:(lia))known)).
 pose(F:=grow_inputs _ _ _ _ _ v I).
 pose(key:=Workspace.field _ _ _ _ _ 0 row).
 eapply(CutState.put _ _ _ _ p h);[apply and_intro;[apply GraftBudget.raw|apply and_intro]| |].
 - eapply transitive;[exact key|];eapply transitive;[exact ws|];eapply transitive;[exact(fst(fst F))|apply ArithmeticTermTowerBounds.increasing].
 - exact(ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ (transitive _ _ _ _ ws(snd(fst F)))src(and_left _ _ _ dest)row).
 - exact(Carriers.height _ _ _ _ _ _ _ depth(and_left _ _ _(and_right _ _ _ dest))(transitive _ _ _ _ vs(snd F))dep).
 - exact(transitive _ _ _ _ bound(v _ (u _ (m _ cs)))).
 - exact(v _ (u _ (m _ cap))).
Qed.

Lemma publish G e z j s inner' (tab:derives G(ready e))
 (fee:le G(ArithmeticScopeCarrier.scope_limit inner')z)
 (fits:forall i,i<4->le G(nth i[e 5;e 6;e 3;e 4]Zero)inner')
 (done0:derives G(CutState.answer e j s)):derives G(Side.saved z j s).
Proof.
 apply(Side.put G z j s inner' (fun i=>nth i[e 5;e 6;e 3;e 4]Zero)fee fits).
 apply and_intro;[exact(and_left _ _ _ tab)|apply and_intro;[exact(and_left _ _ _(and_right _ _ _ tab))|]].
 eapply(CutState.take _ _ _ _ _ done0);intros J f p h m stored paid;rewrite MeasuredRow.ren.
 exact(MeasuredRow.put _ _ _ _ _ _ _ p h (and_left _ _ _(and_right _ _ _ stored))
   (and_right _ _ _(and_right _ _ _ stored))paid).
Qed.
Print Assumptions bring.
Print Assumptions publish.
