From Stdlib Require Import Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import Paths Judgment Demands TheoremFile FileCosts.
From PTSrk.MM0Compiler.Explicit Require Import Sharing.
From PTSrk.MM0Compiler.Explicit Require Wire.
From Stdlib Require Import List.

(** A source trace has only three constructors. Its labels are MM0 atoms.
    Each call names an earlier declaration; a premise is itself a source
    trace. A saved unary proof has at most one incoming edge on this path. *)
Definition row := (option nat * nat)%type.
Section Machine.
Context {g : nat} (declarations : Fin g -> option row).
Inductive trace {n} (local : Fin n -> option nat) : nat -> Type :=
| hyp x a : local x = Some a -> trace local a
| fact i a : declarations i = Some (None,a) -> trace local a
| use i a b : declarations i = Some (Some a,b) -> trace local a -> trace local b.
Arguments hyp {_ _} _ _ _.
Arguments fact {_ _} _ _ _.
Arguments use {_ _} _ {_ _} _ _.

Fixpoint lower {n L a} (env : Fin g -> Fin n) (p : trace L a) : compact g n :=
  match p with hyp x _ _ => atom g x | fact i _ _ => atom g (env i)
  | use i _ q => use_theorem g i (lower env q) end.
Fixpoint instructions {n L a} (p : @trace n L a) :=
  match p with hyp _ _ _ | fact _ _ _ => 1 | use _ _ q => S (instructions q) end.

Theorem instruction_count {n L a} (env : Fin g -> Fin n) (p : trace L a) :
  inline_words (lower env p) = instructions p.
Proof. induction p; cbn; congruence. Qed.

(** XPR7 numbers globals from the start of the file and local variables from
    the innermost binder. Each source step contributes just one indexed opcode. *)
Fixpoint fields {n L a} (global : Fin g -> nat) (local : Fin n -> nat)
  (p : trace L a) : list Wire.field :=
  match p with
  | hyp x _ _ => Wire.tag 1 :: Wire.number (local x) :: nil
  | fact i _ _ => Wire.tag 5 :: Wire.number (global i) :: nil
  | use i _ q => fields global local q ++ (Wire.tag 7 :: Wire.number (global i) :: nil)
  end.
Theorem trace_bytes {n L a} glob (loc : Fin n -> nat) (p : trace L a) w :
  (forall i, w i <= 16) -> Wire.size w (fields glob loc p) <= 17 * instructions p.
Proof.
  intro W; induction p; cbn [fields instructions]; rewrite ?Wire.size_app;
    cbn [Wire.size fold_right]; specialize (W (loc x)) || specialize (W (glob i)); lia.
Qed.

Variable G : Ctx nat g.
Variable meaning : nat -> Term nat g.
Definition statement (r : row) := match r with
| (None,b) => meaning b | (Some a,b) => arr (meaning a) (meaning b) end.
Hypothesis signature_agrees : forall i r, declarations i=Some r -> G !! i = statement r.

Lemma rename_arr {m n} (f : Fin m -> Fin n) (A B : Term nat m) :
  rename f (arr A B) = arr (rename f A) (rename f B).
Proof. unfold arr, shift; cbn. f_equal. rewrite !rename_comp; apply rename_ext; reflexivity. Qed.

Theorem trace_checked {n L a} (env : Fin g -> Fin n) (p : trace L a) (D : Ctx nat n) :
  (forall j, D !! (env j) = rename env (G !! j)) ->
  (forall x u, L x=Some u -> D !! x = rename env (meaning u)) ->
  exists e, expand G (lower env p) env = Some e /\ checks e D (rename env (meaning a)).
Proof.
  intros globals locals; induction p as [x u H|i u H|i u v H q [e [E C]]].
  - exists (variable x); split; [reflexivity | cbn; symmetry; now apply locals].
  - exists (variable (env i)); split; [reflexivity|]. cbn; rewrite globals,(signature_agrees _ _ H); reflexivity.
  - pose proof (signature_agrees _ _ H) as S. cbn [statement] in S.
    cbn [lower expand]. rewrite S,E. unfold arr. cbn beta iota.
    assert (B : rename (weak env) (shift (meaning v)) = shift (rename env (meaning v))).
    { unfold shift; rewrite !rename_comp; apply rename_ext; reflexivity. }
    rewrite B. eexists; split; [reflexivity|]. cbn [checks]. split.
    + rewrite globals,S,rename_arr; reflexivity.
    + split; [exact C | now rewrite cancel].
Qed.
End Machine.

Definition none_at {n} (_ : Fin n) : option nat := None.
Definition one_at {n} a : Fin (S n) -> option nat := fin_match (Some a) none_at.

Section Export.
Context {g : nat} (F : file g) (decl : Fin g -> option row) (meaning : nat -> Term nat g).
Hypothesis prefix_checked : checked_file F.
Hypothesis signature_agrees : forall i r, decl i=Some r -> signature F !! i = statement meaning r.

Definition closed_entry {a} (p : trace decl (@none_at g) a) :=
  entry F (lower decl (fun i => i) p) (meaning a).
Theorem closed_checked a (p : trace decl (@none_at g) a) : checked_file (closed_entry p).
Proof.
  split; [exact prefix_checked |].
  pose proof (trace_checked decl _ _ signature_agrees (fun i => i) p (signature F)) as H.
  rewrite rename_id in H. apply H; [intro; now rewrite rename_id | discriminate].
Qed.
Theorem closed_cost a (p : trace decl (@none_at g) a) :
  file_words (closed_entry p) = 1 + file_words F + instructions decl p + tokens (meaning a).
Proof. unfold closed_entry; cbn [file_words]; rewrite instruction_count; lia. Qed.

Definition unary_entry {a b} (d : explicit g) (p : trace decl (@one_at g a) b) :=
  entry F (lambda g (inline d) (shift (meaning b)) (lower decl fsucc p)) (arr (meaning a) (meaning b)).
Theorem unary_checked a b (d : explicit g) (p : trace decl (@one_at g a) b) r :
  erase d=meaning a -> checks d (signature F) (𝓤 r) -> checked_file (unary_entry d p).
Proof.
  intros E D; split; [exact prefix_checked |].
  pose proof (trace_checked decl _ _ signature_agrees fsucc p (signature F & meaning a)) as H.
  destruct H as [e [K C]].
  - reflexivity.
  - intros x u; dependent elimination x; cbn [one_at none_at fin_match]; [intros [= <-]; reflexivity|discriminate].
  - exists (abstraction d (shift (meaning b)) e); split.
    + cbn [expand]; rewrite expand_inline.
      change (match expand (signature F) (lower decl fsucc p) fsucc with
        | Some t => Some (abstraction d (shift (meaning b)) t) | None => None end =
        Some (abstraction d (shift (meaning b)) e)).
      now rewrite K.
    + cbn [checks]; rewrite E; split; [exists r; exact D | auto].
Qed.
Theorem unary_cost a b (d : explicit g) (p : trace decl (@one_at g a) b) :
  file_words (unary_entry d p) =
  file_words F + instructions decl p + words d + tokens (meaning a) + 2 * tokens (meaning b) + 3.
Proof.
  unfold unary_entry, arr, shift; cbn [file_words inline_words tokens].
  rewrite inline_size, instruction_count, !rename_tokens; lia.
Qed.
Theorem unary_statement a b (d : explicit g) (p : trace decl (@one_at g a) b) :
  longest (signature (unary_entry d p)) =
  Nat.max (longest (signature F)) (1 + tokens (meaning a) + tokens (meaning b)).
Proof. unfold unary_entry, arr, shift; cbn [signature longest tokens]; rewrite rename_tokens; reflexivity. Qed.
End Export.

Definition lift_closed {n} (T : Term nat 0) : Term nat n :=
  rename (fun i : Fin 0 => match i with end) T.
Lemma closed_at_zero T : @lift_closed 0 T = T.
Proof.
  unfold lift_closed. rewrite <- (rename_id T) at 2; apply rename_ext; intro i; inversion i.
Qed.
Lemma closed_at_succ n T : @lift_closed (S n) T = shift (@lift_closed n T).
Proof. unfold lift_closed, shift; rewrite rename_comp; apply rename_ext; intro i; inversion i. Qed.
Lemma instantiate_closed {g} (F : file g) T : checked_file F ->
  TheoremFile.instantiate F (lift_closed T) = Some T.
Proof.
  induction F as [|g F IH c B]; intros H; cbn [TheoremFile.instantiate].
  - now rewrite closed_at_zero.
  - destruct H as [P [e [E _]]]; rewrite E,closed_at_succ,cancel; now apply IH.
Qed.
Theorem realized_original {g} (F : file g) c (T : Term nat 0) :
  checked_file (entry F c (lift_closed T)) -> exists t, @Typing.typ nat RankSorts 0 ε t T.
Proof.
  intros [P [e [_ C]]].
  destruct (eliminate_globals F P _ _ (erase_typing _ _ _ C)) as [t [U [_ [E H]]]].
  rewrite instantiate_closed in E by exact P; inversion E; subst; eauto.
Qed.

Print Assumptions trace_checked.
Print Assumptions trace_bytes.
Print Assumptions closed_checked.
Print Assumptions closed_cost.
Print Assumptions unary_checked.
Print Assumptions unary_cost.
Print Assumptions realized_original.
