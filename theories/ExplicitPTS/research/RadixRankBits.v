From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetALU.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixLevel RadixGroups.
Import ListNotations.
Set Implicit Arguments.

(** Each fork stores two one-bit carries. One adds the size contributions
    of its two children; the other adds the incoming prefix to the left
    child's contribution. Only the current digit crosses either edge. *)
Inductive bank (A:Type) :=
 | lane (contribution:bool) (digits:list bool) (payload:A)
 | branch (sum_carry offset_carry left_digit:bool) (l r:bank A).
Arguments lane {A}.
Arguments branch {A}.

Definition digit x y c := xorb (xorb x y) c.
Definition carry x y c := (x && y) || (x && c) || (y && c).
Lemma adder x y c :
 Nat.b2n x+Nat.b2n y+Nat.b2n c=Nat.b2n (digit x y c)+2*Nat.b2n(carry x y c).
Proof. destruct x,y,c;reflexivity. Qed.

Fixpoint mass {A} (t:bank A) :=
 match t with lane b _ _=>Nat.b2n b |branch c _ _ l r=>mass l+mass r+Nat.b2n c end.
Fixpoint up {A} (t:bank A) : bool*bank A :=
 match t with
 | lane b bs x=>(b,lane false bs x)
 | branch c off _ l r=>
     let '(a,l'):=up l in let '(b,r'):=up r in
     (digit a b c,branch (carry a b c) off a l' r')
 end.
Fixpoint down {A} (p:bool) (t:bank A) : bank A :=
 match t with
 | lane b bs x=>lane b (p::bs) x
 | branch c off a l r=>branch c (carry p a off) a (down p l) (down (digit p a off) r)
 end.
Definition pass {A} (t:bank A) := down false (snd(up t)).

Lemma mass_up {A} (t:bank A) : mass t=Nat.b2n(fst(up t))+2*mass(snd(up t)).
Proof.
 induction t as [b bs x|c off a l L r R];[destruct b;reflexivity|].
 cbn [up];destruct (up l) as [u l'],(up r) as [v r'];cbn [fst snd mass] in *.
 pose proof (adder u v c);lia.
Qed.
Lemma mass_down {A} (t:bank A) : forall p,mass(down p t)=mass t.
Proof. induction t;intro p;cbn [down mass];now rewrite ?IHt1,?IHt2. Qed.

(** Include the as-yet-unemitted high part of a rank. The invariant is
    local to a subtree and holds for every incoming integer prefix. *)
Fixpoint values {A} (t:bank A) (high:nat) :=
 match t with
 | lane _ bs x=>[(x,number(rev bs)+2^(length bs)*high)]
 | branch _ off _ l r=>values l high++values r (high+mass l+Nat.b2n off)
 end.
Lemma append_digit bs b : number (rev (b::bs))=number(rev bs)+2^length bs*Nat.b2n b.
Proof.
 cbn [rev];rewrite number_app,length_rev.
 destruct b;cbn;lia.
Qed.
Lemma pass_value {A} (t:bank A) : forall p high,
 values (down p (snd(up t))) high=values t (Nat.b2n p+2*high).
Proof.
 induction t as [b bs x|c off a l L r R];intros p high.
 - cbn [up snd down values];rewrite append_digit;cbn [length Nat.pow];f_equal;f_equal;nia.
 - cbn [up];destruct (up l) as [u l'] eqn:U,(up r) as [v r'] eqn:V;cbn [snd] in *.
   cbn [down values];rewrite mass_down,L,R.
   pose proof (mass_up l) as M;rewrite U in M;cbn [snd fst] in M.
   pose proof (adder p u off);f_equal;f_equal;lia.
Qed.
Lemma passes_value {A} (t:bank A) w :
 values (Nat.iter w (@pass A) t) 0=values t 0.
Proof. induction w;[reflexivity|]. change (values (down false (snd(up (Nat.iter w (@pass A) t)))) 0=values t 0). now rewrite pass_value. Qed.

Fixpoint width {A} (t:bank A) k :=
 match t with lane _ bs _=>length bs=k |branch _ _ _ l r=>width l k /\ width r k end.
Lemma width_pass {A} (t:bank A) : forall k p,width t k -> width (down p (snd(up t))) (S k).
Proof.
 induction t as [b bs x|c off a l L r R];intros k p W;[cbn in *;congruence|].
 cbn [up];destruct (up l),(up r);cbn [width down snd] in *;intuition.
Qed.
Lemma width_iter {A} (t:bank A) k w : width t k -> width (Nat.iter w (@pass A) t) (w+k).
Proof. intro Fit;induction w;[exact Fit|]. cbn [Nat.iter Nat.add];now apply width_pass. Qed.

Fixpoint result {A} (t:bank A) :=
 match t with lane _ bs x=>[(x,number(rev bs))] |branch _ _ _ l r=>result l++result r end.
Lemma bounded_digits bs : number(rev bs)<2^(length bs).
Proof. pose proof (word_range (rev bs)) as H;now rewrite length_rev in H. Qed.
Lemma result_residue {A} (t:bank A) w : width t w -> forall high,
 map (fun '(x,n)=>(x,n mod 2^w)) (values t high)=result t.
Proof.
 induction t as [b bs x|c o a l L r R];intros W high.
 - cbn [width] in W;subst w;cbn [values result map]. rewrite (Nat.mul_comm (2^length bs)),Nat.Div0.mod_add.
   rewrite Nat.mod_small by apply bounded_digits;reflexivity.
 - cbn [values result];rewrite map_app,L,R by apply W;reflexivity.
Qed.

Fixpoint seed {A} (t:rope (A*bool)) : bank A :=
 match t with Leaf(x,b)=>lane b [] x | Fork l r=>branch false false false (seed l)(seed r) end.
Lemma seed_width {A} (t:rope(A*bool)) : width (seed t) 0.
Proof. induction t as [[x b]|l L r R];cbn;auto. Qed.
Fixpoint prefixes {A} (xs:list(A*bool)) (p:nat) :=
 match xs with []=>[] | (x,b)::ys=>(x,p)::prefixes ys (p+Nat.b2n b) end.
Definition total {A} (xs:list(A*bool)):=fold_right (fun x n=>Nat.b2n(snd x)+n) 0 xs.
Lemma total_app {A} (xs ys:list (A*bool)) : total(xs++ys)=total xs+total ys.
Proof. unfold total;induction xs;cbn;lia. Qed.
Lemma seed_mass {A} (t:rope(A*bool)) : mass(seed t)=total(seq_of t).
Proof. induction t as [[x b]|l L r R];[destruct b;reflexivity|].
 change (mass(seed l)+mass(seed r)+0=total(seq_of l++seq_of r));rewrite total_app,L,R;lia. Qed.
Lemma prefixes_app {A} (xs ys:list (A*bool)) : forall p,
 prefixes (xs++ys) p=prefixes xs p++prefixes ys (p+total xs).
Proof.
 induction xs as [|[x b] xs IH];intro p.
 - change (prefixes ys p=prefixes ys (p+0));now rewrite Nat.add_0_r.
 - change ((x,p)::prefixes (xs++ys) (p+Nat.b2n b) =
    (x,p)::(prefixes xs (p+Nat.b2n b)++prefixes ys (p+(Nat.b2n b+total xs)))).
   now rewrite IH, Nat.add_assoc.
Qed.
Lemma seed_values {A} (t:rope(A*bool)) : forall p,values (seed t) p=prefixes (seq_of t) p.
Proof. induction t as [[x b]|l L r R];intro p.
 - cbn;f_equal;f_equal;lia.
 - cbn [seed values seq_of];rewrite prefixes_app,L,R,seed_mass;cbn;now rewrite Nat.add_0_r.
Qed.

Theorem prefix_readback {A} (t:rope(A*bool)) w :
 result (Nat.iter w (@pass A) (seed t)) =
   map (fun '(x,n)=>(x,n mod 2^w)) (prefixes (seq_of t) 0).
Proof.
 pose proof (@width_iter _ _ _ w (@seed_width A t)) as W;rewrite Nat.add_0_r in W.
 rewrite <-(@result_residue A _ w W 0),passes_value,seed_values;reflexivity.
Qed.
Print Assumptions prefix_readback.
