From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Binary Require Import Raw Program.
From PTSrk.MM0Compiler.Binary Require RawRules Checked File Numbering Depth.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms.
Local Open Scope N_scope.

Fixpoint raw_expr (e : Expr) : term :=
  match e with
  | EVar i => param i | EZ => node 0 [] | ES x => node 1 [raw_expr x]
  | EU x => node 2 [raw_expr x] | EV x => node 3 [raw_expr x]
  | EApp x y => node 4 [raw_expr x;raw_expr y] | EPi x y => node 5 [raw_expr x;raw_expr y]
  | ELam x y => node 6 [raw_expr x;raw_expr y] | ENil => node 7 []
  | ECons x a l => node 8 [raw_expr x;raw_expr a;raw_expr l] end.

Definition raw_atom (a : Atom) :=
  let '(p,args) := a in node
  (match p with PLe => 19 | PLt => 20 | PMax => 21 | PLift => 22 | PSub => 23
   | PRed => 24 | PStel => 31 | PPrefix => 32 | PForm => 33 | PAx => 34 | PH => 35 end)
  (map raw_expr args).

Record script := Script {
  reversed : list instruction; next_slot : nat;
  terms : list (term * nat); proofs : list (nat * nat)
}.
Definition empty := Script [] 0 [] [].
Definition emit op arg s := Script ((op,arg)::reversed s) (next_slot s) (terms s) (proofs s).
Definition reference slot := emit 18 (N.of_nat slot).

Fixpoint lookup {K} (eqb : K -> K -> bool) k (xs : list (K*nat)) :=
  match xs with [] => None | (key,slot)::rest => if eqb k key then Some slot else lookup eqb k rest end.

(** Save every first occurrence of an expression. A formal parameter or common
    subterm reused by MM0 unification must retain its physical pointer. *)
Fixpoint expression t s : option script :=
  match lookup Raw.equal t (terms s) with
  | Some slot => Some (reference slot s)
  | None => match t with
    | param _ => None
    | node id xs =>
      let fix children xs s := match xs with
        | [] => Some s | x::rest => match expression x s with
          | Some s' => children rest s' | None => None end end in
      match children xs s with Some s' =>
        Some (Script ((17,id)::reversed s') (S (next_slot s'))
          ((t,next_slot s')::terms s') (proofs s')) | None => None end
    end end.

Fixpoint pairwise (f : term -> term -> script -> option script) xs ys s :=
  match xs,ys with
  | [],[] => Some s | a::more,b::rest =>
    match f a b s with Some next => pairwise f more rest next | None => None end
  | _,_ => None end.

Lemma pairwise_ext f g xs ys :
  (forall a b s, In a xs -> In b ys -> f a b s = g a b s) ->
  forall s, pairwise f xs ys s = pairwise g xs ys s.
Proof.
  revert ys; induction xs as [|a xs IH]; intros [|b ys] H s; try reflexivity.
  cbn [pairwise]; rewrite H by (now left).
  destruct (g a b s); [apply IH|reflexivity]. intros; apply H; now right.
Qed.

(** Solve a live conversion obligation. unfold_head performs exactly one
    physical definition expansion, so the intermediate term can be written
    at the Unfold instruction. Equal subterms already share their pointer. *)
Fixpoint convert fuel x y s : option script :=
  if Raw.equal x y then Some (emit 24 0 s) else match fuel with
  | O => None
  | S k => match Depth.unfold_head x with
    | Some u => match expression u s with
      | Some s' => convert k u y (emit 27 0 s') | None => None end
    | None => match Depth.unfold_head y with
      | Some u => match expression u (emit 25 0 s) with
        | Some next => convert k u x (emit 27 0 next) | None => None end
      | None => match x,y with
        | node i xs,node j ys => if i =? j then
          pairwise (convert k) xs ys (emit 26 0 s)
          else None
        | _,_ => None end end end end.

Definition bound x y := (Depth.weight x + Depth.weight y)%nat.

(** Once the two raw syntax weights are available, additional fuel cannot
    change success, failure, the instructions, or the heap slots. *)
Theorem convert_stable : forall k l x y s, (bound x y <= k)%nat -> (bound x y <= l)%nat ->
  convert k x y s = convert l x y s.
Proof.
  induction k as [|k IH]; intros [|l] x y s K L;
    try solve [unfold bound in *; pose proof (Depth.positive x); lia].
  cbn [convert]. destruct (Raw.equal x y); [reflexivity|].
  destruct (Depth.unfold_head x) as [u|] eqn:Ex.
  - destruct (expression u s); [|reflexivity].
    pose proof (Depth.unfolding _ _ Ex); apply IH; unfold bound in *; lia.
  - destruct (Depth.unfold_head y) as [v|] eqn:Ey.
    + destruct (expression v _); [|reflexivity].
      pose proof (Depth.unfolding _ _ Ey); apply IH; unfold bound in *; lia.
    + destruct x as [i|i xs], y as [j|j ys]; try reflexivity.
      destruct (i =? j); [|reflexivity]. apply pairwise_ext.
      intros a b st A B. pose proof (Depth.child i xs a A); pose proof (Depth.child j ys b B).
      apply IH; unfold bound in *; lia.
Qed.

Fixpoint expressions xs s :=
  match xs with [] => Some s | x::rest => match expression x s with
    | Some s' => expressions rest s' | None => None end end.

Fixpoint visit (child : nat -> term -> script -> option script) args i hs ids s :=
  match hs,ids with
  | [],[] => Some s
  | h::more,j::rest => if Nat.ltb j i then
      match child j (instantiate args h) s with
      | Some next => visit child args i more rest next | None => None end
    else None
  | _,_ => None end.

(** Build just the selected derivation, saving the raw proof of each reached
    source row after its first call. Premises are visited in declaration order. *)
Fixpoint derive height (budget : term -> term -> nat) cs i target s : option script :=
  match height with O => None | S k =>
  match nth_error cs i with None => None | Some c =>
  match nth_error RawRules.rules (Ground.rule_id c) with None => None | Some schema =>
    let args := map raw_expr (Ground.actuals c) in
    let conclusion := instantiate args (Raw.result schema) in
    let cast := negb (Raw.equal target conclusion) in
    match (if cast then expression target s else Some s) with None => None | Some s' =>
    let proved :=
      match lookup Nat.eqb i (proofs s') with
      | Some slot => Some (reference slot s')
      | None =>
        match visit (derive k budget cs) args i (Raw.assumptions schema) (Ground.refs c) s' with
        | Some t => match expressions args t with
          | Some u => match expression conclusion u with
            | Some v => Some (Script ((21,N.of_nat (Ground.rule_id c))::reversed v)
                (S (next_slot v)) (terms v) ((i,next_slot v)::proofs v))
            | None => None end | None => None end | None => None end end in
    match proved with
    | Some t => if cast then convert (budget target conclusion) target conclusion (emit 23 0 t)
                else Some t | None => None end end end end end.

Definition script_for fuel p :=
  derive (S (Ground.root p)) fuel (Ground.calls p) (Ground.root p) (raw_atom (Ground.claim p)) empty.

Definition propose p := option_map (fun s => rev (reversed s)) (script_for bound p).

Definition export p :=
  match propose p with Some ops => Checked.seal p ops | None => None end.

Theorem exported p file : export p = Some file ->
  exists m a ops, Ground.read None p = Some (m,a) /\ Checked.inspect file = Some p /\
    File.read file = Some ((m,a),ops) /\ Checked.read None file = Some (m,a).
Proof.
  unfold export; destruct (propose p) as [ops|]; [|discriminate].
  intros H; destruct (Checked.seal_exact _ _ _ H) as [m [a facts]].
  now exists m,a,ops.
Qed.

Print Assumptions exported.

Definition compile p :=
  match script_for bound p with
  | Some s => let order := rev (map fst (proofs s)) in
    option_map (fun file => (order,file)) (Numbering.seal p order (rev (reversed s)))
  | None => None end.

Theorem compiled p order file : compile p = Some (order,file) ->
  exists m a q, Ground.read None p = Some (m,a) /\
    Checked.read None file = Some (m,a) /\ Checked.inspect file = Some q /\
    NoDup order /\ nth_error order (Ground.root q) = Some (Ground.root p) /\
    forall i c, nth_error (Ground.calls q) i = Some c ->
      exists j old, nth_error order i = Some j /\ nth_error (Ground.calls p) j = Some old /\
        Numbering.original_call order c = Some old.
Proof.
  unfold compile. destruct (script_for _ _) as [s|]; [|discriminate].
  destruct (Numbering.seal _ _ _) as [f|] eqn:V; [|discriminate].
  intros [= <- <-]. destruct (Numbering.selected _ _ _ _ V) as [m [a [q [G [I [A [_ R]]]]]]].
  destruct (Numbering.agrees_exact _ _ _ A) as [D [Root Rows]].
  exists m,a,q; repeat split; auto. intros i c H; destruct (Rows _ _ H) as [j [E [old O]]].
  exists j,old; auto.
Qed.

Print Assumptions compiled.

Print Assumptions convert_stable.
