(** Fixed elementary widths for all named services. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticShiftEnvelopes ArithmeticRawSubstitutionModelSyntax ArithmeticScopeCarrier ArithmeticTermTowerBounds
 ArithmeticSourceModelWitnesses.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPassCertificateCost Require Rewrite Double.
From ManuscriptSignedSubstitution Require Export Frame.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate. Local Abbreviation ht:=ArithmeticTermTowerBounds.height.
Definition compact v:=it 320 v. Definition calls v:=it 832 v. Definition leaves v:=Workspace.price(calls v).
Definition params v O H W0 R0 P S W R V K X D z p i:=nth i[O;H;W0;R0;compact v;P;calls v;S;W;R;V;K;X;D;leaves v;p;z]Zero.
Lemma assemble G e(F:forall i,derives G(item e i)):derives G(setup e).
Proof. unfold setup;induction resources;cbn[collect];[apply eq_reflexivity|apply and_intro;[apply F|exact IHl]]. Qed.
Lemma expression G t a v h(small:forall i,derives G(Le(a i)v))(cost:ht t<=h):derives G(Le(subst_term a t)(it h v)).
Proof. eapply transitive;[exact(ArithmeticTermTowerBounds.expression_bound t G a v small)|apply ArithmeticTermTowerBounds.height_monotone,cost]. Qed.
Local Ltac levels:=apply ArithmeticTermTowerBounds.height_monotone;lia.
Local Ltac grow:=eapply transitive;[apply ArithmeticTermTowerBounds.increasing|levels].
Lemma scope_budget G v t(T:derives G(Le t v)):derives G(Le(ArithmeticScopeCarrier.scope_limit t)(it 256 v)).
Proof. pose proof(expression G(ArithmeticScopeCarrier.scope_limit(Var 0))(fun _=>t)v 256 (fun _=>T)ltac:(vm_compute;lia))as pay;
 rewrite ArithmeticScopeCarrier.scope_limit_subst in pay;exact pay. Qed.
Theorem funded G v O H W0 R0 P S W R V K X D z p
 (old:derives G(raw W0 R0))(six0:derives G(TypingProgram.model O R0(Succ W0)H))
 (u:derives G(raw(compact v)P))(c:derives G(raw(calls v)S))(raw1:derives G(raw W R))
 (six1:derives G(TypingProgram.model V R(Succ W)K))(trace:derives G(Rewrite.table X D))
 (o:derives G(Le O v))(w:derives G(Le W0 v))(bound:derives G(Le z v))(active:derives G(Le p(leaves v)))
 (rw:derives G(Le(it 1280 v)W))(tv:derives G(Le(it 1536 v)V))(tx:derives G(Le(it 1536 v)X)):
 derives G(setup(params v O H W0 R0 P S W R V K X D z p)).
Proof.
 pose(e:=params v O H W0 R0 P S W R V K X D z p).
 assert(ow:derives G(Le W0(compact v)))by(eapply transitive;[exact w|apply ArithmeticTermTowerBounds.increasing]).
 assert(dom:derives G(Le(domain e)(it 32 v))).
 { pose(a:=fun i=>nth i[z;O]Zero).
   exact(expression G(Double.ceiling(Add(Var 0)(Succ(Var 1))))a v 32
    ltac:(intros [|[|j]];first[exact bound|exact o|destruct j;apply zero]) ltac:(vm_compute;lia)). }
 assert(sc:derives G(Scopes.frame e)).
 { apply and_intro;[exact old|apply and_intro;[exact u|apply and_intro;[exact ow|apply and_intro]]].
   - eapply transitive;[exact(scope_budget _ _ _ w)|levels].
   - unfold Workspace.price; eapply transitive;[apply ArithmeticTermTowerBounds.monotone;exact o|levels]. }
 apply assemble;intro i;destruct i.
 - exact sc.
 - exact six0.
 - exact c.
 - exact raw1.
 - exact six1.
 - exact trace.
 - eapply transitive;[exact o|exact(ArithmeticTermTowerBounds.increasing 832 G v)].
 - exact(ArithmeticTermTowerBounds.height_monotone 320 832 ltac:(lia) G v).
 - eapply transitive;[|exact rw];exact(ArithmeticTermTowerBounds.height_monotone 832 1280 ltac:(lia) G v).
 - pose proof(expression G(ArithmeticRawSubstitutionModelSyntax.target(Var 0))(fun _=>compact v)(compact v)512
    (fun _=>reflexive _ _)ltac:(vm_compute;lia))as pay;rewrite ArithmeticRawSubstitutionModelSyntax.target_subst in pay;exact pay.
 - pose proof(expression G(ArithmeticShiftEnvelopes.limit(Var 0))(fun _=>compact v)(compact v)512
    (fun _=>reflexive _ _)ltac:(vm_compute;lia))as pay;rewrite ArithmeticShiftEnvelopes.limit_subst in pay;exact pay.
 - eapply transitive;[exact(scope_budget G(calls v)(calls v)(reflexive _ _))|eapply transitive;[|exact rw]];
   exact(ArithmeticTermTowerBounds.height_monotone 1088 1280 ltac:(lia) G v).
 - eapply transitive;[|exact rw];exact(ArithmeticTermTowerBounds.height_monotone 985 1280 ltac:(lia) G v).
 - eapply transitive;[exact(ArithmeticTermTowerBounds.monotone 256 G _ _ dom)|exact(ArithmeticTermTowerBounds.height_monotone 288 320 ltac:(lia) G v)].
 - apply reflexive.
 - exact active.
 - eapply transitive;[|exact tx];exact(ArithmeticTermTowerBounds.height_monotone 1344 1536 ltac:(lia) G v).
 - eapply transitive;[|exact tv];exact(ArithmeticTermTowerBounds.height_monotone 1376 1536 ltac:(lia) G v).
Qed.
Print Assumptions funded.
