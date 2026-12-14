(** Every genuine observed pass output, including a discarded recursive
    child of a contraction, has a scope row in the same history observer.
    Its required capacity depends only on the original pass and normal
    carriers. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticScopeCarrier ArithmeticScopePolynomialRecovery ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassBounds ArithmeticParallelPassData ArithmeticParallelPassInduction ArithmeticParallelPassExistence ArithmeticParallelPassModels ArithmeticParallelPassFunctionality ArithmeticTypedSourceParallelContractum ArithmeticSourceModelWitnesses.
Module ArithmeticObservedPassScope.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation raw:=ArithmeticCheckerFacts.model.
Local Abbreviation fact:=ArithmeticCheckerFacts.fact.
Local Abbreviation radius:=ArithmeticParallelPassViewSyntax.radius.
Local Abbreviation shared:=ArithmeticTypedSourceParallelContractum.shared.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation scopes:=ArithmeticParallelPassBounds.scopes.
Local Abbreviation all:=ArithmeticParallelPassData.all_data.
Definition cost (p:fs):=ArithmeticScopePolynomialRecovery.capacity (ArithmeticScopeCarrier.scope_limit (radius p)).
Lemma cost_ren p f:rn f (cost p)=cost (ren f p).
Proof. unfold cost;rewrite ArithmeticScopePolynomialRecovery.capacity_rename,ArithmeticScopeCarrier.scope_limit_rename;reflexivity. Qed.
Definition same G p w q W R n t u a (M:derives G (frame p)) (O:derives G (obs p n t u)) (T:derives G (ready w q)) (A:derives G (all w q n t a)) (U:derives G (raw W R (Succ W))) (B:derives G (Le (cost p) W)):derives G (fact R (Succ W) Scope [n;u]).
Proof.
 pose proof (and_right _ _ _ A) as point;pose proof (and_left _ _ _ point) as run;pose proof (and_left _ _ _ (and_right _ _ _ point)) as sc.
 pose proof (ArithmeticParallelPassFunctionality.observed G (shared w q) p n t a u (ArithmeticTypedSourceParallelContractum.shared_model G w q T) M (or_right _ _ _ run) O) as eq0.
 assert (su:derives G (fact (q 2) (Succ(scopes w)) Scope [n;u])) by (eapply ArithmeticFactTransport.transport;[|exact sc];split;[apply eq_reflexivity|split;[exact eq0|exact tt]]).
 eapply (ArithmeticScopePolynomialRecovery.from_fields G (scopes w) (q 2) W R (radius p) n u);[eapply and_left;do 2 eapply and_right;exact T|exact U|exact B|exact su|exact (ArithmeticParallelPassViewSyntax.field G p n t u 0 O)|exact (ArithmeticParallelPassViewSyntax.field G p n t u 2 O)].
Qed.
Definition with_tables G p w q S R W T n t u (M:derives G (frame p)) (O:derives G (obs p n t u)) (Q:derives G (ready w q)) (U:derives G (raw S R (Succ S))) (A:derives G (fact R (Succ S) Scope [n;t])) (E:derives G (Le (Add n t) w)) (V:derives G (raw W T (Succ W))) (B:derives G (Le (cost p) W)):derives G (fact T (Succ W) Scope [n;u]).
Proof.
 pose proof (ArithmeticParallelPassInduction.total G w q n t Q E (ArithmeticParallelPassExistence.scoped G S R w q n t U Q E A)) as done.
 eapply (ArithmeticParallelPassData.open_result G w q n t _ done);intros J f a mv data;rewrite ArithmeticCheckerFacts.fact_rename.
 pose proof (mv _ M) as m;rewrite frame_rename in m;pose proof (mv _ O) as o;rewrite obs_rename in o;pose proof (mv _ Q) as q0;rewrite ArithmeticParallelPassBounds.ready_rename in q0;pose proof (mv _ V) as v;rewrite ArithmeticCheckerFacts.model_rename in v;pose proof (mv _ B) as b;cbn [rename_formula] in b;rewrite cost_ren in b.
 exact (same J (ren f p) (rn f w) (ArithmeticParallelPassBounds.acted f q) (rn f W) (rn f T) (rn f n) (rn f t) (rn f u) a m o q0 data v b).
Qed.
Theorem destination G p S R W T n t u (M:derives G (frame p)) (O:derives G (obs p n t u)) (U:derives G (raw S R (Succ S))) (A:derives G (fact R (Succ S) Scope [n;t])) (V:derives G (raw W T (Succ W))) (B:derives G (Le (cost p) W)):derives G (fact T (Succ W) Scope [n;u]).
Proof.
 pose (w:=Add (radius p) (radius p));assert (e:derives G (Le (Add n t) w)) by (apply ArithmeticAdditionOrder.monotone;[exact (ArithmeticParallelPassViewSyntax.field G p n t u 0 O)|exact (ArithmeticParallelPassViewSyntax.field G p n t u 1 O)]).
 eapply (ArithmeticParallelPassModels.all_tables G w);intros J f q mv bounds ready;rewrite ArithmeticCheckerFacts.fact_rename.
 pose proof (mv _ M) as m;rewrite frame_rename in m;pose proof (mv _ O) as o;rewrite obs_rename in o;pose proof (mv _ U) as ua;rewrite ArithmeticCheckerFacts.model_rename in ua;pose proof (mv _ A) as aa;rewrite ArithmeticCheckerFacts.fact_rename in aa;pose proof (mv _ V) as v;rewrite ArithmeticCheckerFacts.model_rename in v;pose proof (mv _ B) as b;cbn [rename_formula] in b;rewrite cost_ren in b.
 exact (with_tables J (ren f p) (rn f w) q (rn f S) (rn f R) (rn f W) (rn f T) (rn f n) (rn f t) (rn f u) m o ready ua aa (mv _ e) v b).
Qed.
End ArithmeticObservedPassScope.
Print Assumptions ArithmeticObservedPassScope.destination.
