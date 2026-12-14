From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput ClosedTarget MarkedCursor CompactMachine CompactRecords
  WordBounds RAMScope RAMCode.

(** Every call on a syntax constructor charges one dispatch. Option binds
    release the continuation on failure and evaluate the next field on
    success. Each dispatch constructs at most one fixed-arity output cell. *)
Definition counted A := (option A * nat)%type.
Definition give {A} (x : A) : counted A := (Some x,0).
Definition fail {A} : counted A := (None,0).
Definition charge {A} (x : counted A) : counted A := (fst x,S (snd x)).
Definition bindc {A B} (x : counted A) (f : A -> counted B) : counted B :=
  match fst x with Some a => let v := f a in (fst v,snd x + snd v) | None => (None,snd x) end.
Local Notation "'withC' x ':=' a 'in' b" := (bindc a (fun x => b))
  (at level 200, x name, a at level 100, b at level 200).
Fixpoint meter_raw n (x : RAMInput.node) : counted tree := charge (
  match x with
  | RAMInput.leaf (rSort r) => give (rank r)
  | RAMInput.leaf (rVar k) => if k <? n then give (index k) else fail
  | binary rPi a b => withC u := meter_raw n a in withC v := meter_raw (S n) b in give (ClosedTarget.node prod_tag u v)
  | binary rLam a b => withC u := meter_raw n a in withC v := meter_raw (S n) b in give (ClosedTarget.node lam_tag u v)
  | binary rApp a b => withC u := meter_raw n a in withC v := meter_raw n b in give (ClosedTarget.node app_tag u v)
  | _ => fail
  end).

Fixpoint meter_steps n (x : RAMInput.node) : counted (list (nat * tree)) := charge (
  match x with
  | RAMInput.leaf done => give nil
  | binary (step k) a b => withC t := meter_raw n a in withC ts := meter_steps n b in give ((k,t)::ts)
  | _ => fail end).

Definition meter_path n (x : RAMInput.node) : counted prepared_path := charge (
  match x with
  | binary Framing.path a b =>
      withC t := meter_raw n a in withC ts := meter_steps n b in give (t,ts)
  | _ => fail end).

Fixpoint meter_code n (x : RAMInput.node) : counted CompactMachine.code := charge (
  match x with
  | RAMInput.leaf (eVar k) => if k <? n then give (occurrence (index k)) else fail
  | RAMInput.leaf (eSort r) => give (sort_code r)
  | binary ePi a b => withC u := meter_code n a in withC v := meter_code (S n) b in
      give (product_code u v)
  | ternary eLam a b c => withC u := meter_code n a in withC t := meter_raw (S n) b in
      withC v := meter_code (S n) c in give (lambda_code u t v)
  | quaternary eApp a b c d => withC u := meter_raw n a in withC t := meter_raw (S n) b in
      withC f := meter_code n c in withC v := meter_code n d in give (application_code u t f v)
  | quaternary eCast a b c d => withC u := meter_code n a in withC t := meter_code n b in
      withC p := meter_path n c in withC q := meter_path n d in give (cast_code u t p q)
  | _ => fail end).


Fixpoint meter_context (x : RAMInput.node) : counted (nat * decls) := charge (
  match x with
  | RAMInput.leaf cEmpty => give (0,vacant)
  | binary cExtend a b => withC G := meter_context a in
      withC d := meter_code (fst G) b in give (S (fst G),add (snd G) d)
  | _ => fail end).
Definition meter_claim x := charge (
  match x with
  | ternary Framing.judgment a b c => withC G := meter_context a in
      withC e := meter_code (fst G) b in withC t := meter_raw (fst G) c in
      give (request (fst G) (snd G) e t)
  | _ => fail end).


Definition sim {A} (r : counted A) o k := fst r = o /\ snd r <= k.
Lemma charged {A} (r : counted A) o k : sim r o k -> sim (charge r) o (S k).
Proof. unfold sim,charge; simpl; intuition lia. Qed.
Lemma bind_sim {A B} (r : counted A) (f : A -> counted B) o k w (g : A -> option B) :
  sim r o k -> (forall a, sim (f a) (g a) w) ->
  sim (bindc r f) (match o with Some a => g a | None => None end) (k+w).
Proof.
  unfold sim,bindc; destruct r as [[a|] t]; cbn [fst snd]; intros [<- E] K; [specialize (K a)|];
    cbn [fst snd]; intuition lia.
Qed.
Lemma widen {A} (r : counted A) o k j : sim r o k -> k <= j -> sim r o j.
Proof. unfold sim; intuition lia. Qed.
Local Ltac dispatch := eapply widen; [apply charged;
  repeat (eapply bind_sim; [solve [eauto] | intro]);
  unfold sim,give,fail; cbn [fst snd]; split; [reflexivity|apply Nat.le_refl]|lia].

Lemma raw_meter x : forall n, sim (meter_raw n x) (word_raw n x) (nodes x).
Proof.
  induction x; intros n; destruct t; cbn [meter_raw word_raw nodes];
    repeat match goal with |- context[?k <? ?n] => destruct (k <? n) end; dispatch.
Qed.
Local Hint Resolve raw_meter : core.
Lemma steps_meter x : forall n, sim (meter_steps n x) (word_steps n x) (nodes x).
Proof. induction x; intros n; destruct t; cbn [meter_steps word_steps nodes]; dispatch. Qed.
Local Hint Resolve steps_meter : core.
Lemma path_meter x n : sim (meter_path n x) (word_path n x) (nodes x).
Proof. destruct x; destruct t; cbn [meter_path word_path nodes]; dispatch. Qed.
Local Hint Resolve path_meter : core.
Lemma code_meter x : forall n, sim (meter_code n x) (word_code n x) (nodes x).
Proof.
  induction x; intros n; destruct t; cbn [meter_code word_code nodes];
    repeat match goal with |- context[?k <? ?n] => destruct (k <? n) end; dispatch.
Qed.
Local Hint Resolve code_meter : core.
Lemma context_meter x : sim (meter_context x) (word_context x) (nodes x).
Proof. induction x; destruct t; cbn [meter_context word_context nodes]; dispatch. Qed.
Local Hint Resolve context_meter : core.
Lemma claim_meter x : sim (meter_claim x) (word_claim x) (nodes x).
Proof. destruct x; destruct t; cbn [meter_claim word_claim nodes]; dispatch. Qed.

Fixpoint construct xs : option (list RAMInput.node) * nat :=
  match xs with nil => (Some nil,1)
  | r::rs => let '(tail,k) := construct rs in (push (Framing.code r) tail,S k) end.
Lemma construct_spec xs : construct xs = (fold_right push (Some nil) (map Framing.code xs),S (length xs)).
Proof. induction xs; cbn [construct fold_right length map]; rewrite ?IHxs; reflexivity. Qed.
Definition prepared xs : measured (option query) :=
  let n := length xs in let '(ok,k) := frame_loop (S (2*n)) (want claim::nil) 0 xs in
  if ok then let '(roots,h) := construct xs in match roots with
    | Some (x::nil) => let '(q,w) := meter_claim x in
        Meter q (n+k+h+w+1) (5*k+h+w+1) (h+w+1)
    | _ => Meter None (n+k+h+1) (5*k+h+1) (h+1) end
  else Meter None (n+k+1) (5*k+1) 1.

Theorem prepare_exact xs : out (prepared xs) = parse_words xs /\
  visits (prepared xs) <= 6*S (length xs) /\
  scratch (prepared xs) <= 15*S (length xs) /\ retained (prepared xs) <= 3*S (length xs).
Proof.
  unfold prepared,parse_words,framed; pose proof (frame_loop_correct (S (2*length xs)) (want claim::nil) 0 xs) as H.
  destruct (frame_loop _ _ _ _) as [ok k]; cbn [fst snd] in H; destruct H as [<- H].
  destruct ok; [|cbn [out visits scratch retained];intuition lia].
  rewrite construct_spec; unfold recover.
  destruct (fold_right push (Some nil) (map Framing.code xs)) as [[|x [|y ys]]|] eqn:E;
    cbn [out visits scratch retained]; try solve [intuition lia].
  destruct (claim_meter x) as [V W]; destruct (meter_claim x) as [q w]; cbn [fst snd] in V,W.
  pose proof (read_spells _ _ E) as L. apply (f_equal (@length _)) in L.
  change (length (spell x nil) = length (map Framing.code xs)) in L.
  rewrite spelled_length, length_map in L; cbn [length out visits scratch retained] in *; intuition lia.
Qed.
