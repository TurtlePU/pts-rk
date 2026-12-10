From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0NativeSyntax.
From PTSrk.MM0Compiler.Binary Require Import Words.
Import ListNotations MM0NativeSyntax.
Local Open Scope N_scope.

(** Digits 1 through 255, most significant first. Zero has no digits. *)
Fixpoint put_rank fuel (n:N) tail := match fuel with
| O => tail
| S k => if n =? 0 then tail else
    let pred := n-1 in put_rank k (pred/255) ((1+pred mod 255)::tail)
end.
Fixpoint get_rank acc (input:bytes) := match input with
| [] => None
| 0::rest => Some (acc,rest)
| d::rest => if d <? 256 then get_rank (acc*255+d) rest else None
end.

Lemma get_put_rank fuel n : (N.to_nat n<=fuel)%nat -> forall tail,
  get_rank 0 (put_rank fuel n tail) = get_rank n tail.
Proof. revert n; induction fuel as [|k IH]; intros n H tail.
  - assert (n=0) by lia; now subst.
  - cbn [put_rank]. destruct (n =? 0) eqn:E; [apply N.eqb_eq in E; now subst|].
    apply N.eqb_neq in E.
    assert (n-1 < n) by lia.
    assert ((n-1)/255 <= n-1) by (apply N.div_le_upper_bound; nia).
    rewrite IH by lia. set (r:=(n-1) mod 255).
    assert (R:r<255) by (apply N.mod_lt; discriminate).
    assert (D:1+r<>0) by lia.
    remember (1+r) as d; destruct d as [|d]; [contradiction|].
    assert (B:(N.pos d <? 256)=true) by (apply N.ltb_lt; lia). cbn [get_rank]; rewrite B.
    pose proof (N.div_mod' (n-1) 255); fold r in H2.
    replace ((n-1)/255*255+N.pos d) with n by lia; reflexivity.
Qed.

Fixpoint fits {n} (t:Term nat n) : bool := match t with
| var i => N.of_nat (quote_fin i) <? 4294967296 | 𝓤 _ => true
| app f x | lam f x | Π f x => fits f && fits x end.
Fixpoint put {n} (t:Term nat n) tail : bytes := match t with
| 𝓤 r => 0::put_rank r (N.of_nat r) (0::tail)
| var i => 1::digits 4 (N.of_nat (quote_fin i)) ++ tail
| app f x => 2::put f (put x tail)
| lam a b => 3::put a (put b tail)
| Π a b => 4::put a (put b tail)
end.
Definition pair (m a:Term nat 0) := put m (put a []).
Definition encode (m a:Term nat 0) := if (fits m && fits a)%bool then Some (pair m a) else None.

Fixpoint get fuel depth (input:bytes) : option (Term nat depth * bytes) :=
  match fuel,input with
  | S k,tag::rest => match tag with
    | 0 => match get_rank 0 rest with Some (r,xs)=>Some (𝓤 (N.to_nat r),xs)|None=>None end
    | 1 => match number 4 rest with Some (i,xs)=>
        option_map (fun v=>(var v,xs)) (decode_fin depth (N.to_nat i)) |None=>None end
    | 2 => match get k depth rest with Some (f,xs)=>
        option_map (fun '(x,ys)=>(app f x,ys)) (get k depth xs) |None=>None end
    | 3 | 4 => match get k depth rest with Some (a,xs)=>
        option_map (fun '(b,ys)=>((if tag=?3 then lam a b else Π a b),ys)) (get k (S depth) xs)
        |None=>None end
    | _ => None end
  | _,_ => None end.

Fixpoint height {n} (t:Term nat n) := match t with
| 𝓤 _ | var _ => 1%nat | app x y | lam x y | Π x y => S (Nat.max (height x) (height y)) end.
Lemma rank_length fuel n tail : (length tail <= length (put_rank fuel n tail))%nat.
Proof. revert n tail; induction fuel; intros n tail; cbn [put_rank]; auto.
  destruct (n=?0); auto; eapply Nat.le_trans; [|apply IHfuel]; cbn; lia. Qed.
Lemma put_length {n} (t:Term nat n) tail : (height t+length tail <= length (put t tail))%nat.
Proof. revert tail; induction t; intro tail; cbn [height put length].
  all: try solve [match goal with |- context[put_rank ?r ?v ?xs] => pose proof (rank_length r v xs) end; cbn [length] in *; lia].
  all: try solve [rewrite length_app; lia].
  all: specialize (IHt1 (put t2 tail)); specialize (IHt2 tail); lia.
Qed.

Lemma get_put {n} (t:Term nat n) : fits t=true -> forall fuel tail,
  (height t<=fuel)%nat -> get fuel n (put t tail)=Some(t,tail).
Proof. induction t; cbn [fits]; intros F [|k] tail H; cbn [height] in H; try lia; cbn [put get].
  all: try solve [rewrite get_put_rank by lia; cbn [get_rank]; now rewrite Nat2N.id].
  all: try solve [apply N.ltb_lt in F; rewrite number_digits by exact F; cbn [option_map];
    now rewrite Nat2N.id,decode_quote_fin].
  all: apply Bool.andb_true_iff in F as [A B]; rewrite IHt1,IHt2 by (assumption || lia); reflexivity.
Qed.
Definition decode (input:bytes) :=
  let fuel:=length input in match get fuel 0 input with
  | Some (m,rest)=>match get fuel 0 rest with Some (a,[])=>Some (m,a)|_=>None end
  | None=>None end.
Theorem decode_pair m a : fits m=true -> fits a=true -> decode (pair m a)=Some(m,a).
Proof. intros M A; unfold decode,pair. pose proof (put_length m (put a [])); pose proof (put_length a []).
  rewrite get_put,get_put by (assumption || lia); reflexivity. Qed.
Print Assumptions decode_pair.
