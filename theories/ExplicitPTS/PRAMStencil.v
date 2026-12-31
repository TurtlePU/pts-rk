From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetVector PRAMScan PRAMSourceTape.
Import ListNotations.

(** The grammar is finite. A template is a closed object shared by all
    lengths. The loop binds its zero-based index and the previously built
    output, so its body can build nested search code or a sequence of rows. *)
Inductive scalar:=constant (x:nat)|input (slot:nat)|succ (x:scalar)|plus (x y:scalar)|minus (x y:scalar)
 |times (x y:scalar)|halve (x:scalar)|root (x:scalar)|depth (x:scalar)|power (x:scalar).
Fixpoint read (fields:list nat) x:=match x with
 |constant k=>k|input i=>nth i fields 0|succ a=>S (read fields a)|plus a b=>read fields a+read fields b
 |minus a b=>read fields a-read fields b|times a b=>read fields a*read fields b|halve a=>read fields a/2
 |root a=>Nat.sqrt (read fields a)|depth a=>scan_depth (read fields a)|power a=>2^read fields a end.
Fixpoint concat (left right:tree):=match left with Cell x xs=>Cell x (concat xs right)|_=>right end.
Lemma chain_concat xs ys:concat (chain xs) (chain ys)=chain (xs++ys).
Proof. induction xs;cbn [chain concat List.app];congruence. Qed.
Inductive stencil:=fixed (x:tree)|word (x:scalar)|unary (x:scalar)|slot (i:nat)|pair (a b:stencil)|join (a b:stencil)
 |loop (count:scalar) (seed body:stencil)|zero_case (x:scalar) (yes no:stencil).
Fixpoint build (q:stencil) (fields:list nat) (wires:list tree):tree:=match q with
 |fixed t=>t|word s=>nat_word (read fields s)|unary s=>port_node (read fields s)|slot i=>nth i wires Nil
 |pair a b=>Cell (build a fields wires) (build b fields wires)|join a b=>concat (build a fields wires) (build b fields wires)
 |loop s initial body=>let fix repeat k:=match k with 0=>build initial fields wires
   |S j=>build body (j::fields) (repeat j::wires) end in repeat (read fields s)
 |zero_case x a b=>if read fields x=?0 then build a fields wires else build b fields wires end.
Definition tuple:=fold_right pair (fixed Nil).
Definition tagged n args:=pair (fixed (port_node n)) (tuple args).
Lemma build_tuple xs f v:build (tuple xs) f v=chain (map (fun a=>build a f v) xs).
Proof. induction xs;cbn [tuple fold_right build chain map];congruence. Qed.
Lemma build_loop count initial body f v (family:nat->tree):
 build initial f v=family 0->(forall i,build body (i::f) (family i::v)=family (S i))->
 build (loop count initial body) f v=family (read f count).
Proof. intros Z St;cbn [build];induction (read f count) as [|i IH];[exact Z|cbn;rewrite IH;apply St]. Qed.
