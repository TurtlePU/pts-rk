From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From Equations Require Import Equations.
From PTSrk.PTS Require Import Syntax Context.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Checker MarkedCheck
  ClosedTarget Projection Intervals Streaming.

(** A variable points back to its declaration. Its weakening is kept as
    one displacement, even below several local binders. *)
Fixpoint declaration {n} (G : Ctx nat n) (i : Fin n) : tree * nat :=
  match i in Fin k return Ctx nat k -> tree * nat with
  | fzero => fun G => (prefix_tree (ctx_top G),1)
  | fsucc j => fun G => let '(t,d) := declaration (ctx_pred G) j in (t,S d)
  end G.

Lemma declaration_spec {n} (i : Fin n) : forall G,
  let '(t,d) := declaration G i in prefix_tree (G !! i) = lift d 0 t.
Proof.
  induction i; intros G; dependent elimination G as [prev & A]; cbn [declaration Context.index ctx_top ctx_pred fin_match];
    rewrite prefix_shift; auto.
  specialize (IHi prev); destruct (declaration prev i) as [t d]. cbn [eq_rect]; rewrite IHi.
  exact (lift_insert t d 0 0 ltac:(lia)).
Qed.

Inductive view n :=
| reference (t : Term nat n)
| weakened (decl : tree) (distance : nat)
| substitution (b : Term nat (S n)) (v : Term nat n).
Arguments reference {_} _.
Arguments weakened {_} _ _.
Arguments substitution {_} _ _.

Definition value {n} (v : view n) : tree :=
  match v with
  | reference t => prefix_tree t
  | weakened d k => lift k 0 d
  | substitution b v => prefix_tree (b ◁ v) end.

Fixpoint equal_lift d cells (target : list token) :=
  match cells,target with
  | nil,nil => true
  | c::cs,t::ts => if PairSchedule.token_eq (lifted d c) t then equal_lift d cs ts else false
  | _,_ => false end.
Lemma equal_lift_spec d cells : forall ts, equal_lift d cells ts = true <-> map (lifted d) cells = ts.
Proof.
  induction cells; intros [|t ts]; simpl; try (intuition congruence; fail).
  destruct (PairSchedule.token_eq (lifted d a) t); [rewrite IHcells|]; intuition congruence.
Qed.

Definition matches {n} (v : view n) (T : Term nat n) :=
  match v with
  | reference t => same t T
  | weakened d k => equal_lift k (annotate 0 d) (prefix (prefix_tree T))
  | substitution b x => match_subst b x T end.
Lemma matches_spec {n} (v : view n) T : matches v T = true <-> value v = prefix_tree T.
Proof.
  destruct v; simpl.
  - rewrite same_spec; split; [intros ->; reflexivity | apply prefix_injective].
  - rewrite equal_lift_spec, lifted_prefix; split; [apply prefix_inj | intros ->; reflexivity].
  - rewrite match_subst_spec; split; [intros ->; reflexivity | apply prefix_injective].
Qed.

Definition root_sort (t : tree) := match t with rank i => Some i | _ => None end.
Definition sort_of {n} (v : view n) :=
  match v with
  | reference t => match t with 𝓤 i => Some i | _ => None end
  | weakened d _ => root_sort d
  | substitution b x => match b with
    | 𝓤 i => Some i
    | var i => fin_match (match x with 𝓤 i => Some i | _ => None end) (fun _ => None) i
    | _ => None end end.
Lemma sort_of_spec {n} (v : view n) : sort_of v = root_sort (value v).
Proof.
  destruct v as [t|d k|b x]; [destruct t|destruct d|destruct b]; try reflexivity.
  dependent elimination f; destruct x; reflexivity.
Qed.

Definition rank_of {n} (result : option (view n)) :=
  match result with Some v => sort_of v | None => None end.
Definition expect {n} (result : option (view n)) T :=
  match result with Some v => matches v T | None => false end.

Fixpoint synth {n} (e : explicit n) : Ctx nat n -> option (view n) :=
  match e with
  | variable i => fun G => let '(d,k) := declaration G i in Some (weakened d k)
  | universe _ => fun _ => Some (reference (𝓤 0))
  | product d b => fun G => match rank_of (synth d G), rank_of (synth b (G & erase d)) with
    | Some i,Some j => Some (reference (𝓤 (Nat.max (S i) j))) | _,_ => None end
  | abstraction d B b => fun G => match rank_of (synth d G) with
    | Some _ => if expect (synth b (G & erase d)) B then Some (reference (Π (erase d) B)) else None
    | None => None end
  | application A B f a => fun G => if expect (synth f G) (Π A B) && expect (synth a G) A
    then Some (substitution B (erase a)) else None
  | cast t d c => fun G => match rank_of (synth d G) with
    | Some _ => if expect (synth t G) (start (fst c)) && streaming_pair c (start (fst c)) (erase d)
                then Some (reference (erase d)) else None
    | None => None end end.

Lemma expect_agrees {n} (v : option (view n)) (r : option (Term nat n)) T :
  option_map value v = option_map prefix_tree r -> expect v T = agrees r T.
Proof.
  destruct v as [v|], r as [t|]; simpl; intro H; try discriminate; auto.
  injection H as H; apply Bool.eq_true_iff_eq; rewrite matches_spec, same_spec, H.
  split; [apply prefix_injective | intros ->; reflexivity].
Qed.
Lemma rank_agrees {n} (v : option (view n)) (r : option (Term nat n)) :
  option_map value v = option_map prefix_tree r -> rank_of v = as_sort r.
Proof.
  destruct v as [v|], r as [t|]; simpl; try discriminate; auto.
  intro H; injection H as H; rewrite sort_of_spec,H; destruct t; reflexivity.
Qed.

Theorem synth_agrees {n} (e : explicit n) : forall G,
  option_map value (synth e G) = option_map prefix_tree (infer e G).
Proof.
  induction e; intros G; cbn [infer synth]; try reflexivity.
  all: try solve [pose proof (declaration_spec f G); destruct (declaration G f); simpl in *; congruence].
  all: repeat match goal with
    | H : forall _, _, G : Ctx _ _ |- context[rank_of (synth ?e ?g)] =>
        rewrite (rank_agrees _ _ (H g))
    | H : forall _, _ |- context[expect (synth ?e ?g) ?t] =>
        rewrite (expect_agrees _ _ t (H g))
    end.
  all: rewrite ?streaming_pair_agrees;
    repeat match goal with
    | |- context[match ?r with Some _ => _ | None => _ end] => destruct r
    | |- context[if ?b then _ else _] => destruct b
    end; reflexivity.
Qed.

Fixpoint check_context {n} (D : context n) :=
  match D with empty => true
  | extend G d => check_context G &&
    match rank_of (synth d (erase_context G)) with Some _ => true | None => false end end.

Definition check_tree {n} (D : context n) e T :=
  check_context D && expect (synth e (erase_context D)) T.
Theorem check_tree_spec {n} (D : context n) e T : check_tree D e T = true <-> judgment D e T.
Proof.
  assert (W : check_context D = context_ok D).
  { clear e T; induction D; simpl; auto; rewrite (rank_agrees _ _ (synth_agrees _ _)), IHD; reflexivity. }
  unfold check_tree; rewrite W, (expect_agrees _ _ _ (synth_agrees _ _)); apply verify_spec.
Qed.
