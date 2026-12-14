From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0NativeSyntax.

(** Proof data for the pilot, in the declaration order of the Hilbert
    specification. Every call carries all of its substitution arguments. *)
Scheme All for list.
Inductive trace := Apply (rule : AxiomName) (actuals : list Expr) (premises : list trace).
Definition result := option (Expr * trace).
Local Notation "'take' x '<-' m 'in' f" := (match m with Some x => f | None => None end)
  (at level 200, x name, m at level 100, f at level 200, only parsing).

Definition expr_eq (a b : Expr) : {a=b} + {a<>b}.
Proof. decide equality; apply Nat.eq_dec. Defined.

(** The callers select the appropriate numerical rule by comparing indices. *)
Fixpoint order (strict : bool) (i j : nat) : trace :=
  match i, j with
  | S m, S n => Apply (if strict then A_lts else A_les) [quote_nat m; quote_nat n]
                      [order strict m n]
  | _, _ => if strict then Apply A_lt0 [quote_nat (Nat.pred j)] []
            else Apply A_le0 [quote_nat j] []
  end.

Definition join_lift (op : Expr -> Expr -> Expr) r k a b (left right : result) : result :=
  take l <- left in take h <- right in
  Some (op (fst l) (fst h), Apply r [quote_nat k;a;fst l;b;fst h] [snd l;snd h]).

Fixpoint lift (k : nat) (t : Expr) : result :=
  match t with
  | EU n => Some (t, Apply A_lu [quote_nat k;n] [])
  | EV n =>
      take i <- decode_nat n in
      if i <? k then Some (t, Apply A_lvlo [quote_nat k;n] [order true i k])
      else Some (EV (ES n), Apply A_lvhi [quote_nat k;n] [order false k i])
  | EApp a b => join_lift EApp A_la k a b (lift k a) (lift k b)
  | EPi a b => join_lift EPi A_lp k a b (lift k a) (lift (S k) b)
  | ELam a b => join_lift ELam A_ll k a b (lift k a) (lift (S k) b)
  | _ => None
  end.

Definition under_binder op r k x a b (left raised right : Expr * trace) : result :=
  Some (op (fst left) (fst right),
        Apply r [quote_nat k;x;fst raised;a;fst left;b;fst right]
                [snd left;snd raised;snd right]).

Fixpoint cut (k : nat) (x t : Expr) {struct t} : result :=
  match t with
  | EU n => Some (t, Apply A_su [quote_nat k;n;x] [])
  | EV n =>
      take i <- decode_nat n in
      match Nat.compare i k with
      | Lt => Some (t, Apply A_svlo [quote_nat k;n;x] [order true i k])
      | Eq => Some (x, Apply A_sveq [quote_nat k;x] [])
      | Gt => let j := Nat.pred i in
              Some (EV (quote_nat j), Apply A_svhi [quote_nat k;quote_nat j;x] [order false k j])
      end
  | EApp a b =>
      take l <- cut k x a in take h <- cut k x b in
      Some (EApp (fst l) (fst h), Apply A_sa [quote_nat k;x;a;fst l;b;fst h] [snd l;snd h])
  | EPi a b | ELam a b =>
      take l <- cut k x a in take raised <- lift 0 x in
      take h <- cut (S k) (fst raised) b in
      match t with
      | EPi _ _ => under_binder EPi A_sp k x a b l raised h
      | _ => under_binder ELam A_sl k x a b l raised h
      end
  | _ => None
  end.

Definition identity_at a := ELam (EU a) (ELam v0 v0).
Definition identity_type a := EPi (EU a) (EPi v0 v1).

Definition identity_proof a : trace :=
  let base := Apply A_f0 [v0;v1] [] in
  let inside := Apply A_fl [EZ;a;v0;v0;v1;v0;v1;ENil] [base] in
  let outside := Apply A_fl [one;EZ;EU a;v0;v1;ELam v0 v0;EPi v0 v1;ECons v0 a ENil]
                            [inside] in
  let m := identity_at a in let t := identity_type a in
  Apply A_h_scheme [m;t] [Apply A_coreI [a;m;t] [outside]].

Definition application f x (op arg : Expr * trace) : result :=
  match fst op with
  | EPi a b =>
      if expr_eq a (fst arg) then
        take subst <- cut 0 x b in
        Some (fst subst, Apply A_h_apply [f;x;a;b;fst subst] [snd op;snd arg;snd subst])
      else None
  | _ => None
  end.

(** Synthesize the ordinary one-binder identity by specializing the catalogue
    entry and contracting at the subject. Its domain may itself be a redex. *)
Definition specialized_identity d (domain : Expr * trace) : result :=
  match fst domain with
  | EU a =>
      let poly := identity_at a in
      take call <- application poly d (identity_type a, identity_proof a) domain in
      take body <- cut 0 d (ELam v0 v0) in
      let beta := Apply A_rb [EU a;ELam v0 v0;d;fst body] [snd body] in
      Some (fst call, Apply A_h_subject [EApp poly d;fst body;fst call] [snd call;beta])
  | _ => None
  end.

Fixpoint infer (m : Expr) : result :=
  match m with
  | EU a => Some (EU EZ, Apply A_h_universe [a] [])
  | ELam (EU a) (ELam (EV EZ) (EV EZ)) => Some (identity_type a, identity_proof a)
  | ELam d (EV EZ) => take domain <- infer d in specialized_identity d domain
  | EApp f x => take fn <- infer f in take arg <- infer x in application f x fn arg
  | _ => None
  end.

Definition export (m a : Term nat 0) : option trace :=
  take entry <- infer (quote_term m) in
  if expr_eq (fst entry) (quote_term a) then Some (snd entry) else None.

Definition from_wire_trees (m a : Expr) : option trace :=
  take subject <- decode_term 0 m in take classifier <- decode_term 0 a in
  export subject classifier.

Lemma from_quotes m a :
  from_wire_trees (quote_term m) (quote_term a) = export m a.
Proof. unfold from_wire_trees; now rewrite !decode_quote_term. Qed.
Theorem export_identity (rank : nat) :
  export (lam (𝓤 rank) (lam (var fzero) (var fzero)))
         (Π (𝓤 rank) (Π (var fzero) (var (fsucc fzero)))) =
  Some (identity_proof (quote_nat rank)).
Proof.
  unfold export; change
    ((if expr_eq (identity_type (quote_nat rank)) (identity_type (quote_nat rank))
      then Some (identity_proof (quote_nat rank)) else None) = Some (identity_proof (quote_nat rank))).
  destruct expr_eq; congruence.
Qed.
Print Assumptions from_quotes.
Print Assumptions export_identity.
