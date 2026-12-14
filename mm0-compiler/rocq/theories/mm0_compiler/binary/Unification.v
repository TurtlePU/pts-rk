From Stdlib Require Import Lists.List NArith.NArith Arith.PeanoNat.
From PTSrk.MM0Compiler.Binary Require Import Words Symbols.
From PTSrk.MM0Compiler.Binary Require Fixed.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope bool_scope.

Record node := Node { symbol : N; children : list nat; value : meaning }.

(** Offsets up to the selected declaration point into these fixed bytes.
    Bytes 24..27 are immaterial to directory lookup. *)
Definition directory := Fixed.header ++ [0;0;0;0] ++ Fixed.tables.
Definition stream (definition : bool) (id : nat) : option (nat * bytes) :=
  let entry := (if definition then 48 else 1384)%nat in
  let row := skipn (entry + 8 * id) directory in
  match number 2 row, number 4 (skipn 4 row) with
  | Some (arity,_), Some (base,_) =>
    let off := base + 8 * (arity + (if definition then 1 else 0)) in
    Some (N.to_nat arity, skipn (N.to_nat off) directory)
  | _,_ => None end.

(** The unification heap starts with the actual term pointers. UTermSave
    appends the original pointer before examining its children. The physical
    declarations request the hypotheses from last to first. *)
Inductive operation := End | Ref (index : N) | Head (save : bool) (id : N) | Hyp.
Definition fetch code :=
  match next code with
  | Some (0,0,r) => Some (End,r) | Some (50,i,r) => Some (Ref i,r)
  | Some (48,i,r) => Some (Head false i,r) | Some (49,i,r) => Some (Head true i,r)
  | Some (54,0,r) => Some (Hyp,r) | _ => None end.

Section Verify.
Context {K : Type} (eqb : K -> K -> bool) (shape : K -> option (N * list K)).

Fixpoint run fuel (code : bytes) (st hp hyps : list K) : bool :=
  match fuel with O => false | S k => match fetch code with
  | Some (End,_) => match st,hyps with [],[] => true | _,_ => false end
  | Some (Ref i,rest) => match st,nth_error hp (N.to_nat i) with
    | p::xs,Some q => eqb p q && run k rest xs hp hyps | _,_ => false end
  | Some (Head save id,rest) => match st with [] => false | p::xs =>
    match shape p with Some (tag,args) =>
      (tag =? id) && run k rest (args ++ xs) (if save then hp ++ [p] else hp) hyps
    | None => false end end
  | Some (Hyp,rest) => match st,hyps with
    | [],h::hs => run k rest [h] hp hs | _,_ => false end
  | None => false end end.
End Verify.

Theorem run_map {A B} ea eb sa sb (f : A -> B)
  (eq_ok : forall a b, ea a b = true -> eb (f a) (f b) = true)
  (shape_ok : forall a id xs, sa a = Some (id,xs) -> sb (f a) = Some (id,map f xs)) :
  forall k code st hp hs, run ea sa k code st hp hs = true ->
    run eb sb k code (map f st) (map f hp) (map f hs) = true.
Proof.
  induction k as [|k IH]; intros code st hp hs; cbn [run]; [discriminate|].
  destruct (fetch code) as [[[|i|save id|] rest]|]; try discriminate.
  - destruct st,hs; trivial.
  - destruct st as [|a st]; [discriminate|]. cbn [map].
    rewrite nth_error_map. destruct (nth_error hp _) as [b|]; [|discriminate].
    intros [E H]%Bool.andb_true_iff; apply Bool.andb_true_iff; split; auto.
  - destruct st as [|a st]; [discriminate|]. cbn [map].
    destruct (sa a) as [[tag xs]|] eqn:E; [|discriminate]. rewrite (shape_ok _ _ _ E).
    intros [T H]%Bool.andb_true_iff. rewrite T. cbn [andb].
    specialize (IH _ _ _ _ H); rewrite map_app in IH.
    destruct save; [rewrite map_app in IH|]; exact IH.
  - destruct st,hs; try discriminate. apply IH with (st := [a]).
Qed.

Definition verify fuel code ns := run Nat.eqb
  (fun p => option_map (fun n => (symbol n,children n)) (nth_error ns p)) fuel code.

Definition check def id ns params subject hyps :=
  match stream def id with
  | Some (n,code) => Nat.eqb n (length params) &&
      verify (length code) code ns [subject] params (rev hyps)
  | None => false end.
