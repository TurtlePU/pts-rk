From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMProgram PRAMState PRAMScan PRAMExpressions PRAMColumns PRAMKernels PRAMMatrix
 PRAMProbeLevels PRAMController RAMEraseDriver RequestLayout PRAMSourceTape PRAMStencil PRAMCommandStencil PRAMFormStencil PRAMKernelStencil.
Import ListNotations.

(** The elaborator constructs a closed, first-order source template. Its
    equality with the executable schedule is definitionally checked for
    every record count. The two formats each have a single template. *)
Ltac number_shape n x:=
 lazymatch x with
 |n=>constr:(input 0)
 |context[n]=>lazymatch x with
 |S ?a=>let s:=number_shape n a in constr:(succ s)
 |?a+?b=>let s:=number_shape n a in let t:=number_shape n b in constr:(plus s t)
 |?a-?b=>let s:=number_shape n a in let t:=number_shape n b in constr:(minus s t)
 |?a*?b=>let s:=number_shape n a in let t:=number_shape n b in constr:(times s t)
 |?a/2=>let s:=number_shape n a in constr:(halve s)
 |Nat.sqrt ?a=>let s:=number_shape n a in constr:(root s)
 |scan_depth ?a=>let s:=number_shape n a in constr:(depth s)
 |2^?a=>let s:=number_shape n a in constr:(power s)
 |?other=>fail 1 "unsupported size expression" other end
 |_=>constr:(constant x) end.
Ltac form_shape n e:=lazymatch e with
 |context[n]=>lazymatch e with
 |PRAMExpressions.literal ?a=>let s:=number_shape n a in constr:(PRAMFormStencil.lit s)
 |PRAMExpressions.load ?p ?b=>let s:=number_shape n p in let t:=form_shape n b in constr:(PRAMFormStencil.load s t)
 |PRAMExpressions.half ?a=>let s:=form_shape n a in constr:(PRAMFormStencil.half s)
 |PRAMExpressions.binary ?op ?a ?b=>let s:=form_shape n a in let t:=form_shape n b in constr:(bin op s t)
 |PRAMExpressions.choose ?c ?a ?b=>let u:=form_shape n c in let s:=form_shape n a in let t:=form_shape n b in constr:(PRAMFormStencil.choose u s t)
 |PRAMMatrix.shift ?h ?a=>let s:=number_shape n h in let t:=form_shape n a in constr:(PRAMFormStencil.shift s t)
 |?other=>fail 1 "unsupported form" other end
 |_=>constr:(PRAMFormStencil.plain e) end.
Ltac kernel_shape n k:=lazymatch k with
 |PRAMKernels.column (Put ?q ?p ?e)=>let w:=number_shape n q in let z:=number_shape n p in let t:=form_shape n e in constr:(PRAMKernelStencil.column w z t)
 |PRAMKernels.summed ?q ?p=>let w:=number_shape n q in let z:=number_shape n p in constr:(PRAMKernelStencil.summed w z)
 |PRAMKernels.searched ?q ?a ?b ?c ?d=>let w:=number_shape n q in let u:=number_shape n a in let x:=number_shape n b in
  let y:=number_shape n c in let z:=number_shape n d in constr:(PRAMKernelStencil.searched w u x y z)
 |?other=>fail 1 "unsupported kernel" other end.
Ltac list_shape n ks:=lazymatch ks with
 |@nil _=>constr:(stop)
 |?k::@nil _=>kernel_shape n k
 |?k::?tl=>let a:=kernel_shape n k in let b:=list_shape n tl in constr:(together a b)
 |?a++?b=>let p:=list_shape n a in let q:=list_shape n b in constr:(together p q)
 |PRAMProbeLevels.levels ?q ?h=>let w:=number_shape n q in let d:=number_shape n h in constr:(PRAMKernelStencil.levels w d)
 |?other=>fail 1 "unsupported sequence" other end.
Definition schedule mode n:=PRAMController.schedule mode n (RequestLayout.lanes mode n) (size_for n) (10*(n+1)) (10*(n+1)) n.
Ltac emit_family n:=lazymatch goal with |-PRAMKernelStencil.denote _ ?f = ?source=>
 let ks:=eval cbv beta iota zeta delta -[Nat.add Nat.sub Nat.mul Nat.div Nat.pow Nat.sqrt PRAMScan.scan_depth PRAMMatrix.shift PRAMProbeLevels.levels List.app PRAMExpressions.choose] in source in
 let p:=list_shape n ks in unify f p;reflexivity
 | |- ?other=>fail 1 "unexpected template goal" other end.
Definition compiled mode:{p:family|forall n rest,PRAMKernelStencil.denote (n::rest) p=schedule mode n}.
Proof. destruct mode;eexists;intros n rest;emit_family n. Defined.
Definition source mode:=template (constant 340) (proj1_sig (compiled mode)).
Theorem source_compiles mode n rest v:build (source mode) (n::rest) v=PRAMSourceTape.commands (command_list 340 (schedule mode n)).
Proof. unfold source;rewrite generated,(proj2_sig (compiled mode));reflexivity. Qed.
