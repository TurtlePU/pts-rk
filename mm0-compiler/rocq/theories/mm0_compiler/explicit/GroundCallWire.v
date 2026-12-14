From Stdlib Require Import List Arith.PeanoNat Lia.
From PTSrk.MM0Compiler.Explicit Require Wire.
Import ListNotations Wire.
Local Open Scope list_scope.

Definition leaf t i := [tag t; number i].
Definition global := leaf 5.
Definition local := leaf 1.
Definition sort := leaf 0.
Definition use := leaf 7.
Definition pi a b := tag 4 :: a ++ b.
Definition form a b := a ++ b ++ [tag 4].
Definition lam a body ty := a ++ body ++ tag 3 :: ty.
Definition record body ty := body ++ tag 8 :: ty.
Definition val i := pi (global i) (global i).
Definition val_form i := form (global i) (global i).
Definition identity i := lam (global i) (local 0) (global i).
Definition consume op arg a b := use op ++ arg ++ tag 2 :: val a ++ val b.
Definition abstract_ a body b pack := lam (val_form a) body (val b) ++ use pack.
Definition let_ a body g actual :=
  lam (val_form a) body (val g) ++ actual ++ tag 2 :: val a ++ val g.
Definition marker n := record (sort n) (sort 0).
Definition carrier rank a b := record (form (val_form a) (val_form b)) (sort rank).
Definition intro id a b := record (lam (form (val_form a) (val_form b)) (identity id) (val id))
  (pi (pi (val a) (val b)) (val id)).
Definition elim id a b := record
  (lam (val_form id) (lam (val_form a) (identity b) (val b)) (pi (val a) (val b)))
  (pi (val id) (pi (val a) (val b))).
Definition triple id rank a b := carrier rank a b ++ intro id a b ++ elim id a b.
Definition witness a := record (identity a) (val a).

Section Bound.
Variable w : nat -> nat.
Hypothesis width : forall i, w i <= 16.
Local Abbreviation sz := (Wire.size w).
Ltac cost := unfold consume,abstract_,let_,triple,carrier,intro,elim,witness,identity,
  val_form,val,lam,record,pi,form,global,local,sort,use,leaf in *;
  repeat (rewrite ?Wire.size_app in *; progress cbn [Wire.size fold_right List.app] in *);
  repeat match goal with |- context [w ?i] =>
    first [match goal with H : w i <= 16 |- _ => fail 2 end |
      let H:=fresh in pose proof (width i) as H] end; lia.
Lemma value_size a : sz (val a) <= 35.
Proof. cost. Qed.
Theorem consumed_operand op arg a b :
  sz (consume op arg a b) <= 88 + sz arg.
Proof. unfold consume; rewrite !Wire.size_app. cbn [Wire.size fold_right].
  rewrite Wire.size_app. pose proof (value_size a); pose proof (value_size b).
  unfold use,leaf; cbn [Wire.size fold_right]. specialize (width op); lia. Qed.
Lemma binder_bytes a body b pack : sz (abstract_ a body b pack) <= 88 + sz body.
Proof. cost. Qed.
Lemma shared_let_bytes a body g actual : sz (let_ a body g actual) <= 142 + sz body + sz actual.
Proof. cost. Qed.
Lemma reference_bytes t i : sz (leaf t i) <= 17.
Proof. unfold leaf; cbn [Wire.size fold_right]. specialize (width i); lia. Qed.
Lemma close_bytes body i : sz (record body (val i)) <= 36 + sz body.
Proof. unfold record; rewrite Wire.size_app. cbn [Wire.size fold_right]; pose proof (value_size i); lia. Qed.
Theorem suffix_triple_bytes id rank a b : sz (triple id rank a b) <= 730.
Proof. cost. Qed.
Inductive statement := universe (rank:nat) | value (i:nat) | pack (d b i:nat)
  | open_ (i d b:nat) | empty.
Definition literal s := match s with universe r => sort r | value i => val i
  | pack d b i => pi (pi (val d) (val b)) (val i) | open_ i d b => pi (val i) (pi (val d) (val b))
  | empty => pi (sort 0) (local 0) end.
Theorem maximum_statement s : sz (literal s) <= 107.
Proof. destruct s; unfold literal; cost. Qed.
End Bound.
Print Assumptions consumed_operand.
Print Assumptions shared_let_bytes.
Print Assumptions suffix_triple_bytes.
Print Assumptions maximum_statement.

(** One MMB instruction pushes at most one stack item. A Ref is itself a
    physical instruction. No constant in the inequality depends on arity. *)
Inductive stack_run : nat -> list (nat*bool) -> nat -> Prop :=
| done s : stack_run s [] s
| next s k (push : bool) tl out : k <= s ->
    stack_run ((s-k) + (if push then 1 else 0)) tl out ->
    stack_run s ((k,push)::tl) out.
Theorem operand_budget s ops out : stack_run s ops out ->
  fold_right (fun op n => fst op+n) 0 ops + out <= s+length ops.
Proof. induction 1; cbn; [lia|destruct push; cbn in *; lia]. Qed.
Print Assumptions operand_budget.

(** Independent serialized oracle: one atom, seed, a k-premise rule, and
    r nested calls. The preceding result is the first actual at every call. *)
Definition catmap {X} (f:X->list field) := flat_map f.
Definition kid a j := match j with 0 => a | S h => a+2+3*h end.
Definition wide_prefix k a :=
  catmap marker ([2;1;0;0;0;1;k] ++ repeat 0 k ++ [0;2;0;0]) ++
  marker 0 ++ witness a ++
  catmap (fun h => triple (kid a (S h)) (S (S h)) a (kid a h)) (seq 0 k) ++
  witness (kid a k).
Fixpoint segments a k todo budget prev seed : list field :=
  match todo,budget with
  | S rem,S room => consume (kid a todo+2) (global (if Nat.eqb todo k then prev else seed)) a (kid a rem)
      ++ segments a k rem room prev seed
  | _,_ => [] end.
Fixpoint chunks fuel a k todo f prev seed id : list (list field) :=
  match fuel,todo with S more,S _ =>
    let rem := todo-64 in
    record (global f ++ segments a k todo 64 prev seed) (val (kid a rem))
       :: chunks more a k rem id prev seed (S id)
  | _,_ => [] end.
Fixpoint repeats r a k law seed prev id : list (list field) :=
  match r with 0 => [] | S n =>
    let rows := chunks k a k k law prev seed id in
    rows ++ repeats n a k law seed (id+length rows-1) (id+length rows) end.
Definition wide k r :=
  let a:=11+k in let law:=a+2+3*k in
  let rows:=repeats r a k law (S a) (S a) (S law) in
  number (S law + length rows) :: wide_prefix k a ++ concat rows.

(** Whole-file accounting before serialization. A shared node is a leaf
    reference at all its uses. Its right hand side occurs in one binding. *)
Inductive body :=
| cite (tag_ id:nat)
| operand (op a b:nat) (f x:body)
| binder (a b op:nat) (e:body)
| saved (a g:nat) (e actual:body).
Fixpoint code e := match e with cite t i => leaf t i
  | operand op a b f x => code f ++ consume op (code x) a b
  | binder a b op e => abstract_ a (code e) b op
  | saved a g e x => let_ a (code e) g (code x) end.
Fixpoint nodes e := match e with cite _ _ => 1 | operand _ _ _ f x | saved _ _ f x => 1+nodes f+nodes x
  | binder _ _ _ e => 1+nodes e end.
Inductive item := mark (n:nat) | suffix (id rank a b:nat) | slot (a:nat) | proof (e:body) (a:nat).
Definition write i := match i with mark n => marker n | suffix id r a b => triple id r a b
  | slot a => witness a | proof e a => record (code e) (val a) end.
Definition charges i := match i with proof e _ => (0,1+nodes e) | _ => (1,0) end.
Definition total f xs := fold_right (fun i n => f (charges i)+n) 0 xs.
Theorem complete_file w (W : forall i, w i<=16) lines count :
  36 + Wire.size w (number count :: flat_map write lines) <=
    52 + 730 * total (@fst nat nat) lines + 142 * total (@snd nat nat) lines.
Proof.
  assert (B : forall e, Wire.size w (code e) <= 142*nodes e).
  { induction e; cbn [code nodes].
    - pose proof (reference_bytes w W tag_ id); lia.
    - rewrite Wire.size_app. pose proof (consumed_operand w W op (code e2) a b); lia.
    - pose proof (binder_bytes w W a (code e) b op); lia.
    - pose proof (shared_let_bytes w W a (code e1) g (code e2)); lia. }
  assert (J : forall i, Wire.size w (write i) <= 730*fst (charges i)+142*snd (charges i)).
  { intros [n|i r a b|a|e a]; cbn [write charges fst snd].
    - unfold marker,record,sort,leaf. cbn [Wire.size fold_right List.app]. specialize (W n) as N.
      specialize (W 0); lia.
    - pose proof (suffix_triple_bytes w W i r a b); lia.
    - unfold witness,identity,val,lam,record,pi,global,local,leaf.
      cbn [Wire.size fold_right List.app]. specialize (W a) as N. specialize (W 0); lia.
    - pose proof (close_bytes w W (code e) a). specialize (B e); lia. }
  assert (L : Wire.size w (flat_map write lines) <=
      730*total (@fst nat nat) lines+142*total (@snd nat nat) lines).
  { unfold total. induction lines as [|i rest IH]; [cbn; lia|].
    change (Wire.size w (write i ++ flat_map write rest) <=
      730*(fst (charges i)+total (@fst nat nat) rest) +
      142*(snd (charges i)+total (@snd nat nat) rest)).
    fold (total (@fst nat nat) rest) in IH. fold (total (@snd nat nat) rest) in IH.
    rewrite Wire.size_app. specialize (J i); lia. }
  cbn [Wire.size fold_right]. specialize (W count); lia.
Qed.
Print Assumptions complete_file.
