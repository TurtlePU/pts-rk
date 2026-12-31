From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState PRAMScan PRAMSourceTape PRAMStencil MachinePorts.
Import ListNotations.

(** Reify a fixed unrolled family of commands. Only numbers in the
    stencil grammar may depend on the input. The final conversion checks
    both the emitted instruction fields and their complete lane programs. *)
Ltac quote_scalar f x:=
 lazymatch x with
 |PRAMStencil.read f ?a=>constr:(a)
 |S ?a=>let u:=quote_scalar f a in constr:(succ u)
 |Nat.add ?a ?b=>let u:=quote_scalar f a in let v:=quote_scalar f b in constr:(plus u v)
 |Nat.sub ?a ?b=>let u:=quote_scalar f a in let v:=quote_scalar f b in constr:(minus u v)
 |Nat.mul ?a ?b=>let u:=quote_scalar f a in let v:=quote_scalar f b in constr:(times u v)
 |Nat.div ?a 2=>let u:=quote_scalar f a in constr:(halve u)
 |Nat.sqrt ?a=>let u:=quote_scalar f a in constr:(root u)
 |scan_depth ?a=>let u:=quote_scalar f a in constr:(depth u)
 |Nat.pow 2 ?a=>let u:=quote_scalar f a in constr:(power u)
 | _=>constr:(constant x)
 end.
Ltac quote_expr f e:=
 let t:=eval hnf in e in
 lazymatch t with
 |Const ?x=>let a:=quote_scalar f x in constr:(PRAMStencil.tagged 0 [word a])
 |Lane=>constr:(fixed (expr_node Lane))
 |Var ?r=>constr:(fixed (expr_node (Var r)))
 |Half ?e=>let a:=quote_expr f e in constr:(PRAMStencil.tagged 3 [a])
 |ReadAt ?s ?e=>let a:=quote_expr f e in constr:(PRAMStencil.tagged 4 [fixed (port_node (side s));a])
 |Calc ?op ?e ?g=>let a:=quote_expr f e in let b:=quote_expr f g in
    constr:(PRAMStencil.tagged 5 [fixed (port_node (arithmetic_tag op));a;b])
 |Select ?e ?g ?k=>let a:=quote_expr f e in let b:=quote_expr f g in let c:=quote_expr f k in
    constr:(PRAMStencil.tagged 6 [a;b;c])
 end.
Ltac quote_program f code:=
 let t:=eval hnf in code in
 lazymatch t with
 |Publish ?e ?g=>let a:=quote_expr f e in let b:=quote_expr f g in constr:(PRAMStencil.tagged 0 [a;b])
 |Assign ?r ?e ?tail=>let a:=quote_expr f e in let b:=quote_program f tail in
    constr:(PRAMStencil.tagged 1 [fixed (port_node (register r));a;b])
 |Branch ?e ?g ?h=>let a:=quote_expr f e in let b:=quote_program f g in let c:=quote_program f h in
    constr:(PRAMStencil.tagged 2 [a;b;c])
 end.
Ltac quote_command_with f ren c:=
 let cmd:=eval hnf in c in
 lazymatch cmd with Command ?n ?l ?r ?d ?e=>
 let size:=quote_scalar f n in let left:=eval cbv beta in (ren l) in let right:=eval cbv beta in (ren r) in
 let dst:=eval cbv beta in (ren d) in let a:=quote_scalar f left in let b:=quote_scalar f right in let out:=quote_scalar f dst in
 let p:=quote_program f e in constr:(tuple [word size;unary a;unary b;unary out;p]) end.
Ltac quote_command f c:=
 lazymatch c with
 |rename ?ren ?cmd=>quote_command_with f ren cmd
 |_=>let id:=constr:(fun x:nat=>x) in quote_command_with f id c
 end.
Ltac quote_list f cs:=
 let xs:=eval hnf in cs in
 lazymatch xs with
 |nil=>constr:(fixed Nil)
 |?c::?tail=>let a:=quote_command f c in let b:=quote_list f tail in constr:(pair a b)
 end.
Definition represents (cs:list nat->list command):={t:stencil |forall f v,build t f v=commands (cs f)}.
Definition template {cs} (p:represents cs):=proj1_sig p.
Lemma emitted cs (p:represents cs):forall f v,build (template p) f v=commands (cs f).
Proof. apply (proj2_sig p). Qed.
Lemma join_emits a b f v xs ys:build a f v=commands xs->build b f v=commands ys->build (join a b) f v=commands (xs++ys).
Proof. intros A B;cbn [build];rewrite A,B;unfold commands;rewrite map_app;apply chain_concat. Qed.
Ltac quote_commands:=
 unshelve eexists;[shelve|];intros f v;
 lazymatch goal with |-build ?a f v=commands ?cs=>
   let raw:=eval cbv beta iota zeta in cs in let t:=quote_list f raw in unify a t;reflexivity end.
