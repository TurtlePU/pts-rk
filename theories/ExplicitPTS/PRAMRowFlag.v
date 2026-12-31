From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix PRAMController
 PRAMDescriptors PRAMSimplePlan PRAMSourceCode PRAMControllerData.
Import ListNotations.

Definition dispatched op tag head eqval app inline endpoint:=if op=?0 then 1 else if op=?1 then 0 else
 if op=?2 then Nat.b2n (negb (head=?0)) else if op=?6 then endpoint else if op=?3 then
 if (tag=?3)||(tag=?4) then inline else eqval else if tag=?4 then app else eqval.
Lemma computed_flag s r:value s r record_flag=
 dispatched (s 320 r) (s 321 r) (s 274 r) (s 273 r) (s 275 r) (s 276 r) (s 278 r).
Proof. unfold record_flag,dispatched;rewrite !choose_value,!tag_at_row,present_word;cbn [lit cell add value calculate];rewrite !tag_at_row;
 destruct (s 320 r=?0),(s 320 r=?1),(s 320 r=?2),(s 320 r=?6),(s 320 r=?3);try reflexivity;
 destruct (s 321 r=?3),(s 321 r=?4);reflexivity. Qed.
Theorem outputs_at mode n q arena cap fresh stepcap s r:r<q->
 let a:=simple_input mode n q arena fresh s in let u:=ordinary_input mode n q arena fresh s in
 let e:=ends_input mode n q arena cap fresh s in let z:=flags_input mode n q arena cap fresh s in
 semantics (schedule mode n q arena cap fresh stepcap) s 279 r=
 dispatched (s 320 r) (s 321 r) (u 274 r) (u 273 r) (a 275 r) (e 276 r) (z 278 r).
Proof. intros R a u e z;rewrite schedule_row,computed_flag by exact R;fold z;
 destruct (flag_inputs mode n q arena cap fresh s r) as [Eq [Head [App Open]]];fold z u a e in Eq,Head,App,Open;
 destruct (register_flow mode n q arena cap fresh s 320 ltac:(right;lia) r) as [_ [_ [_ [_ [_ [Op _]]]]]];
 destruct (register_flow mode n q arena cap fresh s 321 ltac:(right;lia) r) as [_ [_ [_ [_ [_ [Tag _]]]]]];
 fold z in Op,Tag;now rewrite Eq,Head,App,Open,Op,Tag.
Qed.
Corollary idle_row mode n q arena cap fresh steps s i:i<q->s 320 i=0->
 semantics (schedule mode n q arena cap fresh steps) s 279 i=1.
Proof. intros I A;rewrite outputs_at,A by exact I;reflexivity. Qed.
Corollary impossible_row mode n q arena cap fresh steps s i:i<q->s 320 i=1->
 semantics (schedule mode n q arena cap fresh steps) s 279 i=0.
Proof. intros I A;rewrite outputs_at,A by exact I;reflexivity. Qed.
Corollary path_row mode n q arena cap fresh steps s i:i<q->s 320 i=6->
 semantics (schedule mode n q arena cap fresh steps) s 279 i=
 flags_input mode n q arena cap fresh s 278 i.
Proof. intros I A;rewrite outputs_at,A by exact I;reflexivity. Qed.
