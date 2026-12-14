From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0NativeSyntax.
From PTSrk.MM0Compiler.Binary Require Import Words.
Import ListNotations MM0NativeSyntax.
Local Open Scope N_scope.

(** Each group ends with seven payload bits and a continuation bit. The
    preceding ordinary octets bring the cumulative length to a power of two. *)
Definition groups := [0;0;1;3;7]%nat.
Definition order (n:N) : nat :=
  if n <? 128 then 1 else if n <? 16384 then 2 else if n <? 536870912 then 3
  else if n <? 1152921504606846976 then 4 else 5.
Definition fits_nat n := n / 1152921504606846976 <? 8.
Definition radix k := 256 ^ N.of_nat k.
Fixpoint capacity (ks:list nat) : N :=
  match ks with [] => 1 | k::rest => (radix k * 128) * capacity rest end.

Fixpoint raw k (n:N) tail : bytes :=
  match k with O => tail | S i => raw i (n/256) ((n mod 256)::tail) end.
Fixpoint take_raw k (acc:N) (xs:bytes) : option (N * bytes) :=
  match k with
  | O => Some(acc,xs)
  | S i => match take_raw i acc xs with
           | Some(v,b::rest) => if b <? 256 then Some(v*256+b,rest) else None
           | _ => None end
  end.
Lemma take_raw_put k : forall n acc tail, n < radix k ->
  take_raw k acc (raw k n tail) = Some(acc*radix k+n,tail).
Proof.
  induction k as [|k IH]; intros n acc tail H.
  - change (n<1) in H. cbn [raw take_raw]. change (radix O) with 1. f_equal; f_equal; lia.
  - assert (R: radix (S k) = radix k * 256).
    { unfold radix. rewrite Nat2N.inj_succ, N.pow_succ_r by lia. lia. }
    rewrite R in *. cbn [take_raw raw].
    rewrite IH by (apply N.div_lt_upper_bound; lia).
    rewrite (proj2 (N.ltb_lt _ _) (N.mod_lt n 256 ltac:(lia))).
    pose proof (N.div_mod' n 256). f_equal; f_equal; nia.
Qed.

Definition group k x marker tail := raw k (x/128) ((x mod 128 + marker)::tail).
Definition take_group k acc xs :=
  match take_raw k acc xs with
  | Some(v,b::rest) => if b <? 256 then Some(v*128+b mod 128,128 <=? b,rest) else None
  | _ => None end.
Lemma take_group_put k x acc (flag:bool) tail : x < radix k * 128 ->
  take_group k acc (group k x (if flag then 128 else 0) tail) =
    Some(acc*(radix k*128)+x,flag,tail).
Proof.
  intro H. unfold take_group,group. rewrite take_raw_put by (apply N.div_lt_upper_bound; lia).
  pose proof (N.mod_lt x 128 ltac:(lia)).
  pose proof (N.div_mod' x 128).
  destruct flag; cbv iota.
  - rewrite (proj2 (N.ltb_lt (x mod 128 + 128) 256) ltac:(lia)), (proj2 (N.leb_le 128 (x mod 128 + 128)) (N.le_add_l 128 (x mod 128))).
    rewrite N.add_mod by lia. rewrite N.mod_same,N.add_0_r by lia.
    repeat rewrite N.mod_mod by lia. f_equal; f_equal; f_equal; nia.
  - rewrite N.add_0_r, (proj2 (N.ltb_lt (x mod 128) 256) ltac:(lia)), (proj2 (N.leb_gt 128 (x mod 128)) ltac:(lia)).
    rewrite N.mod_mod by lia. f_equal; f_equal; f_equal; nia.
Qed.

Fixpoint field (ks:list nat) n tail : bytes :=
  match ks with
  | [] => tail
  | [k] => group k n 0 tail
  | k::rest => group k (n/capacity rest) 128 (field rest (n mod capacity rest) tail)
  end.
Fixpoint take_field ks acc xs : option (N * nat * bytes) :=
  match ks with [] => None | k::rest =>
    match take_group k acc xs with
    | Some(v,false,tail) => Some(v,1%nat,tail)
    | Some(v,true,tail) => match take_field rest v tail with
       | Some(n,len,ys) => Some(n,S len,ys) | None => None end
    | None => None end
  end.
Lemma capacity_pos ks : 0 < capacity ks.
Proof. induction ks; cbn [capacity]; [lia|]. unfold radix. pose proof (N.pow_nonzero 256 (N.of_nat a) ltac:(lia)). nia. Qed.
Lemma take_field_put ks : ks<>[] -> forall more n acc tail, n < capacity ks ->
  take_field (ks++more) acc (field ks n tail) = Some(acc*capacity ks+n,length ks,tail).
Proof.
  induction ks as [|k ks IH]; [congruence|]. intros _ more n acc tail H.
  destruct ks as [|j js].
  - cbn [capacity] in *. rewrite N.mul_1_r in *. cbn [List.app take_field field length].
    rewrite (take_group_put k n acc false) by exact H. reflexivity.
  - set (r:=capacity (j::js)). assert (P:0<r) by apply capacity_pos.
    change (n < radix k *128*r) in H.
    change (match take_group k acc (group k (n/r) 128 (field (j::js) (n mod r) tail)) with
     | Some(v,false,ys) => Some(v,1%nat,ys)
     | Some(v,true,ys) => match take_field ((j::js)++more) v ys with
       | Some(a,len,zs) => Some(a,S len,zs) | None => None end | None => None end = Some(acc*(radix k*128*r)+n,S(length(j::js)),tail)).
    rewrite (take_group_put k (n/r) acc true) by (apply N.div_lt_upper_bound; nia).
    rewrite IH by (discriminate || apply N.mod_lt; lia).
    change (Some((acc*(radix k*128)+n/r)*r+n mod r,S(length(j::js)),tail)=
            Some(acc*(radix k*128*r)+n,S(length(j::js)),tail)).
    pose proof (N.div_mod' n r). f_equal; f_equal; f_equal; nia.
Qed.
Definition put_nat n := field (firstn (order n) groups) n.
Definition get_nat xs :=
  match take_field groups 0 xs with
  | Some(n,len,rest) => if (fits_nat n && Nat.eqb len (order n))%bool then Some(n,rest) else None
  | None => None end.
Lemma get_put_nat n tail : fits_nat n=true -> get_nat (put_nat n tail)=Some(n,tail).
Proof.
 intro H. unfold get_nat,put_nat.
 assert (B:n<9223372036854775808). { unfold fits_nat in H. apply N.ltb_lt in H.
   pose proof (N.div_mod' n 1152921504606846976).
   pose proof (N.mod_lt n 1152921504606846976 ltac:(lia)); lia. }
 assert (K:take_field groups 0 (field (firstn (order n) groups) n tail)=Some(n,order n,tail)).
 { unfold order; repeat match goal with |- context[if ?test then _ else _] =>
   lazymatch test with N.ltb _ _ => destruct test eqn:? | _ => fail end end;
 repeat match goal with H:(_ <? _)=true |- _ => apply N.ltb_lt in H
                      | H:(_ <? _)=false |- _ => apply N.ltb_ge in H end;
 match goal with |- context[field (firstn ?w groups) _ _] =>
   let rest := eval compute in (skipn w groups) in
   let c := eval vm_compute in (capacity (firstn w groups)) in
   pose proof (take_field_put (firstn w groups) ltac:(discriminate) rest n 0 tail
      ltac:(change (n < c); lia)) as T;
   change ((firstn w groups)++rest)%list with groups in T; exact T
 end. } now rewrite K,H,Nat.eqb_refl.
Qed.

Fixpoint fits {n} (t:Term nat n) : bool := match t with
| var i => fits_nat (N.of_nat (quote_fin i)) | 𝓤 r => fits_nat (N.of_nat r)
| app f x | lam f x | Π f x => (fits f && fits x)%bool end.
Fixpoint put {n} (t:Term nat n) tail : bytes := match t with
| 𝓤 r => 0::put_nat (N.of_nat r) tail
| var i => 1::put_nat (N.of_nat (quote_fin i)) tail
| app f x => 2::put f (put x tail)
| lam a b => 3::put a (put b tail)
| Π a b => 4::put a (put b tail)
end.
Definition pair (m a:Term nat 0) := put m (put a []).
Definition encode (m a:Term nat 0) := if (fits m && fits a)%bool then Some (pair m a) else None.

Fixpoint get fuel depth (input:bytes) : option (Term nat depth * bytes) :=
  match fuel,input with
  | S k,tag::rest => match tag with
    | 0 => match get_nat rest with Some (r,xs)=>Some (𝓤 (N.to_nat r),xs)|None=>None end
    | 1 => match get_nat rest with Some (i,xs)=>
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
Lemma raw_length k n tail : (length tail <= length (raw k n tail))%nat.
Proof. revert n tail; induction k; intros; cbn; [lia|]. specialize (IHk (n/256) ((n mod 256)::tail)); cbn in IHk; lia. Qed.
Lemma field_length ks n tail : (length tail <= length (field ks n tail))%nat.
Proof. revert n tail; induction ks as [|k ks IH]; intros; cbn [field]; [lia|].
 destruct ks as [|j rest]; unfold group.
 - eapply Nat.le_trans; [|apply raw_length]; cbn [length]; lia.
 - eapply Nat.le_trans; [|apply raw_length]; cbn [length].
   specialize (IH (n mod capacity (j::rest)) tail); lia.
Qed.
Lemma put_length {n} (t:Term nat n) tail : (height t+length tail <= length (put t tail))%nat.
Proof. revert tail; induction t; intro tail; cbn [height put length].
  all: try solve [unfold put_nat; match goal with |- context[field ?ks ?v ?xs] => pose proof (field_length ks v xs) end; cbn [length] in *; lia].
  all: specialize (IHt1 (put t2 tail)); specialize (IHt2 tail); lia.
Qed.

Lemma get_put {n} (t:Term nat n) : fits t=true -> forall fuel tail,
  (height t<=fuel)%nat -> get fuel n (put t tail)=Some(t,tail).
Proof. induction t; cbn [fits]; intros F [|k] tail H; cbn [height] in H; try lia; cbn [put get].
  all: try solve [rewrite get_put_nat by exact F; cbn [option_map]; rewrite Nat2N.id; (reflexivity || now rewrite decode_quote_fin)].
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
