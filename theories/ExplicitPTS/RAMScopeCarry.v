From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RecordCodec TreeScopeDriver RAMCompactPreparation
 RAMEraseArena RAMEraseProgram RAMEraseInputs RAMForestDirectory RequestSources RequestSlots PRAMScan PRAMProgram PRAMState
 PRAMExpressions PRAMColumns PRAMRectExact PRAMMatrix PRAMCache RadixMachine MachineRun.

Definition kept p:=p<32 \/34<p<320.
Lemma scope_keeps n s p:kept p->forall i,run (TreeScopeDriver.program n) s p i=s p i.
Proof.
 intros P i;unfold kept in P;unfold TreeScopeDriver.program;rewrite run_app;set (u:=run (TreeScopeDriver.prep n) s).
 unfold conjunction;rewrite !run_app;cbn [run];rewrite untouched by (change (p<>33);lia).
 rewrite other_scans by lia;rewrite untouched by (change (p<>32);lia).
 set (op:=Put n 34 TreeScopeDriver.check);assert (Allowed:allowed 320 op) by (unfold op;repeat constructor).
 destruct (update_correct 320 op s s Allowed (fun _ _ _=>eq_refl)) as [_ K].
 unfold u,TreeScopeDriver.prep;change (run (PRAMColumns.code 320 op) s p i=s p i);rewrite K by lia.
 unfold update,assign;cbn [op PRAMColumns.port];rewrite (proj2 (Nat.eqb_neq 34 p) ltac:(lia));reflexivity.
Qed.
Lemma after_scope ws bits s z:RAMCompactPreparation.prepared ws bits s->
 (forall p,kept p->forall i,z p i=s p i)->RAMCompactPreparation.prepared ws bits z.
Proof.
 intros P Keep;unfold kept in Keep;destruct P as [F Sc Ports Meta Image Dir Par Rank].
 destruct Ports as [[T [E [G Count]]] Depth Binder Pos Outside];destruct Meta as [Fields [Off [Ext Stride]]].
 set (xs:=records ws);fold xs in F,Sc,Image,Dir,Par,Rank,T,E,G,Count,Depth,Binder,Pos,Outside,Fields,Off,Ext,Stride.
 assert (M:RAMEraseArena.meta xs z).
 { split;[intros f i I;rewrite Keep by (destruct f;cbn [field_port];lia);apply Fields,I|].
   split;[intro p;rewrite !Keep by lia;apply Off|split;[intro p;rewrite Keep by lia;apply Ext|rewrite Keep by lia;exact Stride]]. }
 constructor;fold xs.
 - rewrite Keep by lia;exact F.
 - rewrite Keep by lia;exact Sc.
 - apply operand_ports;[exact M|repeat split;try intro i;rewrite Keep by lia;auto
   |intros p I;rewrite Keep by lia;apply Depth,I|intros p I;rewrite Keep by lia;apply Binder,I].
 - exact M.
 - eapply image_transfer;[exact Image|intros q Q;apply Keep;lia].
 - destruct Dir as [_ [_ [_ [_ Table]]]];split;[intros i;rewrite Keep by lia;apply T|].
   split;[intros i;rewrite Keep by lia;apply E|];split;[intros i;rewrite Keep by lia;apply G|].
   split;[rewrite Keep by lia;exact Count|intros t K i;rewrite Keep by lia;apply Table,K].
 - intros p I;rewrite Keep by lia;apply Par,I.
 - intros p;cbv zeta;intro I;rewrite Keep by lia;exact (Rank p I).
Qed.
