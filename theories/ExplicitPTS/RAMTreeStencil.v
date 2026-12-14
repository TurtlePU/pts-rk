From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits Framing PRAMScan PRAMProgram PRAMState PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 TreeKeys TreeMove TreeDriver TreeLandmarks TreeScopeDriver FrameDriver PRAMSourceTape PRAMStencil PRAMCommandStencil
 PRAMFormStencil PRAMKernelStencil RAMStencilQuote.
Import ListNotations.

Ltac form_term f e:=
 lazymatch e with
 |context [f] =>
 let t:=eval hnf in e in
 lazymatch t with
 |PRAMExpressions.literal ?n=>let a:=quote_scalar f n in constr:(PRAMFormStencil.lit a)
 |PRAMExpressions.index=>constr:(PRAMFormStencil.index)
 |PRAMExpressions.half ?a=>let s:=form_term f a in constr:(PRAMFormStencil.half s)
 |PRAMExpressions.load ?p ?a=>let q:=quote_scalar f p in let s:=form_term f a in constr:(PRAMFormStencil.load q s)
 |PRAMExpressions.binary ?op ?a ?b=>let x:=form_term f a in let y:=form_term f b in constr:(PRAMFormStencil.bin op x y)
 end
 |_=>constr:(PRAMFormStencil.plain e)
 end.
Ltac tree_kernel f k:=
 let t:=eval hnf in k in lazymatch t with
 |PRAMKernels.column ?op=>let cmd:=eval hnf in op in lazymatch cmd with Put ?n ?p ?e=>
   let a:=quote_scalar f n in let b:=quote_scalar f p in let c:=form_term f e in constr:(PRAMKernelStencil.column a b c) end
 |PRAMKernels.summed ?n ?p=>let a:=quote_scalar f n in let b:=quote_scalar f p in constr:(PRAMKernelStencil.summed a b)
 |PRAMKernels.searched ?q ?n ?p ?s ?d=>let a:=quote_scalar f q in let b:=quote_scalar f n in
   let c:=quote_scalar f p in let l:=quote_scalar f s in let dst:=quote_scalar f d in constr:(PRAMKernelStencil.searched a b c l dst)
 end.
Ltac tree_stages f ks:=let xs:=eval hnf in ks in lazymatch xs with
 |nil=>constr:(PRAMKernelStencil.stop)
 |?k::?tl=>let a:=tree_kernel f k in let b:=tree_stages f tl in constr:(together a b)
 end.
Definition represents_stages (ks:list nat->list kernel):={q:family|forall f,PRAMKernelStencil.denote f q=ks f}.
Ltac reify_stages:=unshelve eexists;[shelve|];intro f;
 lazymatch goal with |-PRAMKernelStencil.denote ?f ?q = ?ks =>
 let t:=tree_stages f ks in unify q t;reflexivity end.
Definition zero:represents_stages (fun _=>word_stages 0).
Proof. unfold represents_stages;reify_stages. Defined.
Definition nonzero i:represents_stages (fun f=>word_stages (S (read f i))).
Proof. unfold represents_stages;reify_stages. Defined.
Definition move n:=zero_case n (PRAMKernelStencil.template (constant 64) (proj1_sig zero))
 (PRAMKernelStencil.template (constant 64) (proj1_sig (nonzero (minus n (constant 1))))).
Local Opaque zero nonzero.
Lemma move_at n f v:build (move n) f v=PRAMSourceTape.commands (TreeMove.commands (read f n)).
Proof.
 unfold move;cbn [build];destruct (read f n) eqn:N;cbn [Nat.eqb];rewrite generated;unfold TreeMove.commands.
 - rewrite (proj2_sig zero);reflexivity.
 - rewrite (proj2_sig (nonzero _));cbn [read];rewrite N;replace (S n0-1) with n0 by lia;reflexivity.
Qed.
Definition save n:RAMStencilQuote.represents (fun f=>[save_body;save_domains (read f n)]).
Proof. unfold RAMStencilQuote.represents;quote_commands. Defined.
Definition moved n:=join (move n) (RAMStencilQuote.template (save n)).
Lemma moved_at n f v:build (moved n) f v=PRAMSourceTape.commands (TreeMove.commands (read f n)++[save_body;save_domains (read f n)]).
Proof. unfold moved;apply build_join;[apply move_at|apply emitted]. Qed.
Definition scope n:=join (placed n (constant 34) (plain TreeScopeDriver.check) (constant 320))
 (PRAMCommandStencil.conjunction n (constant 34) (constant 32) (constant 33)).
Lemma scope_at n f v:build (scope n) f v=PRAMSourceTape.commands (TreeScopeDriver.program (read f n)).
Proof.
 unfold scope,TreeScopeDriver.program;apply build_join;[rewrite placed_at,plain_value;reflexivity|apply conjunction_at].
Qed.
Definition quarters n:=halve (halve n).
Lemma quarters_at n f:read f (quarters n)=read f n/4.
Proof. cbn [quarters read];rewrite Nat.Div0.div_div;reflexivity. Qed.
Definition marking frame words:=join frame (moved (quarters words)).
Lemma marking_at words frame f v:build frame f v=PRAMSourceTape.commands (FrameDriver.driver (read f words) Framing.claim)->
 build (marking frame words) f v=PRAMSourceTape.commands (TreeLandmarks.mark (read f words)).
Proof. intros F;unfold marking,mark,TreeDriver.from_words;rewrite <-app_assoc;apply build_join;[exact F|now rewrite moved_at,quarters_at]. Qed.
