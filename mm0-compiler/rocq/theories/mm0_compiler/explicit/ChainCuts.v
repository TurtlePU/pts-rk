From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks AbstractRewriting Congruence Reduction.
From PTSrk.ExplicitPTS Require Import Paths Judgment TheoremFile Demands FileCosts.
From PTSrk.MM0Compiler.Explicit Require Import Sharing.
From PTSrk.MM0Compiler.Explicit Require Ground Chain Wire.

(** A cut lists the independent axiom slots with this conclusion and this
    predecessor. File entries and the following lists are read newest first. *)
Inductive options := missing | first (slot : nat) | extra (prev : options) (slot : nat).
Inductive path := seed (at_ : nat) (choices : options)
                | edge (prev : path) (at_ : nat) (choices : options).
Definition goal p := match p with seed a _ | edge _ a _ => a end.
Inductive arity := none | one | two.
Definition claim {n} r a : Term nat n := Π (𝓤 r)
  (match a with none => var fzero | one => arr (var fzero) (var fzero)
   | two => dup_type (var fzero) end).
Fixpoint cut_types r c : list (Term nat 0) := match c with
  | missing => claim r none :: nil | first _ => claim r one :: nil
  | extra c _ => claim r two :: cut_types r c end.
Fixpoint statements p := match p with seed _ c => cut_types 0 c
  | edge prev _ c => cut_types 1 c ++ statements prev end.

(** Only public classifiers enter this comparison. All proof instructions,
    including references to earlier private definitions, are unrestricted. *)
Inductive matches : forall {g}, file g -> list (Term nat 0) -> Prop :=
| no_claims {g} (F : file g) : matches F nil
| next_claim {g} (F : file g) code types T : matches F types ->
    matches (entry F code (Ground.lift_closed T)) (T::types).
Fixpoint subjects k {g} (F : file g) : option (list (Term nat 0)) :=
  match k with 0 => Some nil | S j => match F with empty_file => None
  | entry prev c _ => match expand (signature prev) c (fun i => i) with
    | None => None | Some e => match instantiate prev (erase e), subjects j prev with
      | Some t, Some ts => Some (t::ts) | _,_ => None end end end end.
Definition closed (T t : Term nat 0) := @typ nat RankSorts 0 ε t T.
Lemma checked_subjects {g} (F : file g) types : matches F types -> checked_file F ->
  exists ts, subjects (length types) F = Some ts /\ Forall2 closed types ts.
Proof.
  induction 1 as [g F|g F c types T M IH]; intros C.
  - exists nil; split; constructor.
  - destruct C as [P [e [E H]]]. destruct (IH P) as [ts [S A]].
    destruct (eliminate_globals F P _ _ (erase_typing _ _ _ H)) as [t [U [V [K D]]]].
    rewrite Ground.instantiate_closed in K by exact P. injection K as <-.
    exists (t::ts); cbn [length subjects]; rewrite E,V,S. split; [reflexivity|now constructor].
Qed.
Lemma lift_typed {n} (G : Ctx nat n) t T : closed T t ->
  G ⊢ Ground.lift_closed t ⇐ Ground.lift_closed T.
Proof. intro H. induction G; [now rewrite !Ground.closed_at_zero|].
  rewrite !Ground.closed_at_succ. now apply weakening. Qed.

Definition qhead {n} (ts : list (Term nat 0)) : Term nat n :=
  Ground.lift_closed (hd (𝓤 0) ts).
Fixpoint choose {n} (T : Term nat n) (law : nat -> Term nat n) c ts : Term nat n :=
  match c with missing => qhead ts $ T | first i => qhead ts $ T $ law i
  | extra prev i => qhead ts $ T $ choose T law prev (tl ts) $ law i end.
Fixpoint all_slots (P : nat -> Prop) c : Prop := match c with missing => True
  | first i => P i | extra prev i => all_slots P prev /\ P i end.

Lemma replace_arr {m n} (f : Fin m -> Term nat n) A B :
  replace f (arr A B) = arr (replace f A) (replace f B).
Proof. unfold arr, shift; cbn. f_equal. rewrite replace_rename,rename_replace.
  apply replace_ext; reflexivity. Qed.

Lemma use_claim {n} (G : Ctx nat n) r a t T : closed (claim r a) t -> G ⊢ T ⇐ 𝓤 r ->
  G ⊢ Ground.lift_closed t $ T ⇐
    match a with none => T | one => arr T T | two => dup_type T end.
Proof.
  intros C H. pose proof (lift_typed G _ _ C) as F. destruct a.
  - exact (typ_app (𝓤 r) F H).
  - change (G ⊢ Ground.lift_closed t $ T ⇐ arr T T).
    replace (arr T T) with ((arr (var fzero) (var fzero)) ◁ T) by reflexivity.
    exact (typ_app (𝓤 r) F H).
  - replace (dup_type T) with (dup_type (var fzero) ◁ T) by (unfold subst, dup_type; now rewrite !replace_arr).
    exact (typ_app (𝓤 r) F H).
Qed.
Lemma choose_typed {n} (G : Ctx nat n) r T law c ts :
  Forall2 closed (cut_types r c) ts -> G ⊢ T ⇐ 𝓤 r ->
  all_slots (fun i => G ⊢ law i ⇐ T) c -> G ⊢ choose T law c ts ⇐ T.
Proof.
  revert ts. induction c as [|i|c IH i]; intros ts C H A; inversion C; subst; cbn [choose qhead hd tl].
  - exact (use_claim G r none _ _ H2 H).
  - eapply Chain.call; [eapply (use_claim G r one); eassumption|exact A].
  - destruct A as [L R]. eapply Chain.call; [|exact R]. eapply Chain.call.
    + eapply (use_claim G r two); eassumption.
    + apply IH; assumption.
Qed.

Definition required (D : nat -> option Ground.row) (r : Ground.row) :=
  all_slots (fun i => D i = Some r).
Fixpoint declared D p : Prop := match p with
  | seed a c => required D (None,a) c
  | edge prev b c => declared D prev /\ required D (Some (goal prev),b) c end.
Fixpoint interpret {n} (A law : nat -> Term nat n) p ts : Term nat n :=
  match p with seed a c => choose (A a) law c ts
  | edge prev b c => choose (arr (A (goal prev)) (A b)) law c ts $
      interpret A law prev (skipn (length (cut_types 1 c)) ts) end.

Lemma slots_map P Q c : (forall i, P i -> Q i) -> all_slots P c -> all_slots Q c.
Proof. intros H. induction c; cbn; intuition. Qed.
Lemma cut_prefix {X Y} (R : X -> Y -> Prop) xs rest ys :
  Forall2 R (xs ++ rest) ys ->
  Forall2 R xs (firstn (length xs) ys) /\ Forall2 R rest (skipn (length xs) ys).
Proof. revert ys. induction xs; intros ys H; [cbn; auto using Forall2_nil|].
  inversion H; subst. cbn. split; [constructor; [assumption|apply IHxs]|apply IHxs]; assumption. Qed.
Lemma choose_prefix {n} (T : Term nat n) law c r ts :
  choose T law c (firstn (length (cut_types r c)) ts) = choose T law c ts.
Proof. revert ts. induction c; intros [|t ts]; cbn [choose cut_types length firstn tl qhead hd]; auto.
  all: now rewrite IHc. Qed.
Lemma arrow_type {n} (G : Ctx nat n) A B : G ⊢ A ⇐ 𝓤 0 -> G ⊢ B ⇐ 𝓤 0 -> G ⊢ arr A B ⇐ 𝓤 1.
Proof. intros H K. eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0);
  [exact H|exact (weakening RankSorts _ _ A K)|reflexivity]. Qed.

Theorem model_transport {n} (G : Ctx nat n) D A law p ts :
  (forall a, G ⊢ A a ⇐ 𝓤 0) ->
  (forall i r, D i=Some r -> G ⊢ law i ⇐ Ground.statement A r) ->
  declared D p -> Forall2 closed (statements p) ts -> G ⊢ interpret A law p ts ⇐ A (goal p).
Proof.
  intros S H. revert ts. induction p as [a c|p IH b c]; intros ts Dp C; cbn [interpret goal].
  - eapply (choose_typed G 0); [exact C|apply S|]. eapply slots_map; [|exact Dp].
    intros i E; exact (H i _ E).
  - destruct Dp as [P O]. apply cut_prefix in C as [L R].
    eapply Chain.call; [|exact (IH _ P R)]. rewrite <- (choose_prefix _ _ _ 1 ts).
    eapply (choose_typed G 1); [exact L|now apply arrow_type|].
    eapply slots_map; [|exact O]. intros i E; exact (H i _ E).
Qed.
Theorem stock_all_models {g} (F : file g) D p : checked_file F -> matches F (statements p) ->
  declared D p -> exists ts, subjects (length (statements p)) F = Some ts /\
  forall n (G : Ctx nat n) A law, (forall a, G ⊢ A a ⇐ 𝓤 0) ->
    (forall i r, D i=Some r -> G ⊢ law i ⇐ Ground.statement A r) ->
    G ⊢ interpret A law p ts ⇐ A (goal p).
Proof. intros K M P. destruct (checked_subjects _ _ M K) as [ts [E C]].
  exists ts. split; [exact E|]. intros; eapply model_transport; eassumption. Qed.
Print Assumptions stock_all_models.

(** Instructions produced by the compiler. Public numbers have the fixed
    classifier U0. Both selector ranks and all local indices fit one byte. *)
Inductive line := label (id : nat) | unary (rank : nat) | binary (rank : nat) (right : bool).
Definition code_for {n} (l : line) : explicit n := match l with
  | label i => universe i
  | unary r => abstraction (universe r) (arr (var fzero) (var fzero))
      (abstraction (variable fzero) (var (fsucc fzero)) (variable fzero))
  | binary r take_new => abstraction (universe r) (dup_type (var fzero))
      (abstraction (variable fzero) (arr (var (fsucc fzero)) (var (fsucc fzero)))
        (abstraction (variable (fsucc fzero)) (var (fsucc (fsucc fzero)))
          (variable (if take_new then fzero else fsucc fzero)))) end.
Definition type_for {n} l : Term nat n := match l with label _ => 𝓤 0
  | unary r => claim r one | binary r _ => claim r two end.
Lemma line_types {n} (G : Ctx nat n) l : checks (code_for l) G (type_for l).
Proof. destruct l as [i|r|r []]; cbn; eauto 14. Qed.
Definition subject l := erase (@code_for 0 l).
Fixpoint file_of (ls : list line) : file (length ls) := match ls with
  | nil => empty_file | l::rest => entry (file_of rest) (inline (code_for l)) (type_for l) end.
Lemma file_checked ls : checked_file (file_of ls).
Proof. induction ls; [exact I|]. split; [assumption|]. exists (code_for a).
  split; [apply expand_inline|apply line_types]. Qed.
Lemma read_lines ls prefix : subjects (length ls) (file_of (ls++prefix)) = Some (map subject ls).
Proof.
  induction ls as [|l ls IH]; [reflexivity|]. cbn [length List.app file_of subjects map].
  rewrite expand_inline,IH.
  replace (erase (code_for l)) with (@Ground.lift_closed (length (ls++prefix)) (subject l))
    by (destruct l as [| |r []]; reflexivity).
  now rewrite Ground.instantiate_closed by apply file_checked.
Qed.
Lemma line_matches ls prefix : matches (file_of (ls++prefix)) (map (@type_for 0) ls).
Proof. induction ls as [|l ls IH]; [constructor|]. cbn [List.app map file_of].
  replace (@type_for (length (ls++prefix)) l) with (@Ground.lift_closed (length (ls++prefix)) (@type_for 0 l))
    by (destruct l; reflexivity). now constructor. Qed.

Fixpoint listed c := match c with missing => nil | first i => i::nil
  | extra prev i => i :: listed prev end.
Fixpoint has_first c : Prop := match c with missing => False | first _ => True
  | extra prev _ => has_first prev end.
Fixpoint lines r i c := match c with missing => nil | first _ => unary r :: nil
  | extra prev j => binary r (Nat.eqb i j) :: lines r i prev end.
Fixpoint proofs (pick : nat -> nat) p := match p with
  | seed a c => lines 0 (pick a) c
  | edge prev b c => lines 1 (pick b) c ++ proofs pick prev end.
Fixpoint labels p := match p with
  | seed a c => listed c ++ length (listed c) :: a :: nil
  | edge prev b c => listed c ++ length (listed c) :: b :: labels prev end.
Definition public_fields name p := map label (labels p ++ name::nil).
Definition emitted name p pick := file_of (proofs pick p ++ public_fields name p).
Fixpoint selected pick p : Prop := match p with seed a c => has_first c /\ In (pick a) (listed c)
  | edge prev b c => selected pick prev /\ has_first c /\ In (pick b) (listed c) end.
Lemma lines_claims r i c : has_first c -> map (@type_for 0) (lines r i c) = cut_types r c.
Proof. induction c; cbn; intros; [contradiction|reflexivity|now rewrite IHc]. Qed.
Lemma proof_claims pick p : selected pick p -> map (@type_for 0) (proofs pick p) = statements p.
Proof. induction p; cbn; [intros [H _]; now apply lines_claims|].
  intros [P [H _]]. now rewrite map_app, lines_claims, IHp. Qed.
Theorem emitted_public name p pick : selected pick p ->
  checked_file (emitted name p pick) /\ matches (emitted name p pick) (statements p).
Proof. intros H. split; [apply file_checked|]. rewrite <- (proof_claims _ _ H); apply line_matches. Qed.

Lemma unary_beta {n} r (T x : Term nat n) :
  Ground.lift_closed (subject (unary r)) $ T $ x ↠ᵝ x.
Proof. eapply rtc_step; [apply step_app_left, step_beta|]. apply rtc_in, step_beta. Qed.
Lemma binary_beta {n} r b (T x y : Term nat n) :
  Ground.lift_closed (subject (binary r b)) $ T $ x $ y ↠ᵝ (if b then y else x).
Proof.
  destruct b; eapply rtc_step; [apply step_app_left,step_app_left,step_beta|..].
  all: try (apply step_app_left,step_app_left,step_beta).
  all: eapply rtc_step; [apply step_app_left,step_beta|].
  all: eapply rtc_step; [apply step_beta|].
  - reflexivity.
  - change (shift x ◁ y ↠ᵝ x). rewrite cancel; reflexivity.
Qed.

Lemma chosen_slot {n} (T : Term nat n) law r i c rest : In i (listed c) ->
  choose T law c (map subject (lines r i c) ++ rest) ↠ᵝ law i.
Proof.
  induction c as [|j|c IH j]; cbn [listed]; intros H; [contradiction| |].
  - destruct H as [<-|[]]. apply unary_beta.
  - cbn [lines map List.app choose tl]. destruct (Nat.eqb_spec i j) as [->|N].
    + apply (binary_beta _ true).
    + transitivity (choose T law c (map subject (lines r i c) ++ rest)).
      * apply (binary_beta _ false).
      * apply IH. destruct H as [E|H]; [congruence|exact H].
Qed.
Fixpoint source_term {n} (law : nat -> Term nat n) pick p := match p with
  | seed a _ => law (pick a) | edge prev b _ => law (pick b) $ source_term law pick prev end.
Theorem preserves_calls {n} (A law : nat -> Term nat n) pick p : selected pick p ->
  interpret A law p (map subject (proofs pick p)) ↠ᵝ source_term law pick p.
Proof.
  induction p as [a c|p IH b c]; intros S.
  - destruct S as [_ H]. cbn [interpret proofs source_term]. rewrite <- app_nil_r at 1.
    now apply chosen_slot.
  - destruct S as [P [C H]]. cbn [interpret proofs source_term]. rewrite map_app.
    apply (app_cong_par nat (fun n => RTC (step nat n))).
    + now apply chosen_slot.
    + assert (L : length (cut_types 1 c) = length (map subject (lines 1 (pick b) c))).
      { rewrite <- (lines_claims 1 (pick b) c C), !length_map; reflexivity. }
      rewrite L,skipn_app,skipn_all,Nat.sub_diag; cbn. now apply IH.
Qed.
Theorem emitted_fidelity {n} name p pick (A law : nat -> Term nat n) : selected pick p ->
  exists ts, subjects (length (statements p)) (emitted name p pick) = Some ts /\
  interpret A law p ts ↠ᵝ source_term law pick p.
Proof.
  intro H. exists (map subject (proofs pick p)); split; [|now apply preserves_calls].
  rewrite <- (proof_claims _ _ H),length_map. apply read_lines.
Qed.
Print Assumptions emitted_public.
Print Assumptions emitted_fidelity.

(** These are the fields written to XPR7, including every public label and
    statement. The two counts are cuts and available axiom declarations. *)
Definition line_fields l :=
  Wire.evidence (@code_for 0 l) ++ Wire.tag 8 :: Wire.raw (@type_for 0 l).
Definition payload name p pick :=
  let ls := proofs pick p ++ public_fields name p in
  Wire.number (length ls) :: flat_map line_fields (rev ls).
Fixpoint cut_count p := match p with seed _ _ => 1 | edge prev _ _ => S (cut_count prev) end.
Fixpoint slot_count p := match p with seed _ c => length (listed c)
  | edge prev _ c => slot_count prev + length (listed c) end.
Lemma lines_length r i c : length (lines r i c) = length (listed c).
Proof. induction c; cbn; congruence. Qed.
Lemma proof_length pick p : length (proofs pick p) = slot_count p.
Proof. induction p; cbn; rewrite ?length_app,lines_length; lia. Qed.
Lemma label_length p : length (labels p) = 2*cut_count p + slot_count p.
Proof. induction p; cbn; rewrite length_app; cbn; lia. Qed.

Section Widths.
Variable w : nat -> nat.
Hypothesis wide : forall id, 1 <= w id <= 16.
Hypothesis short : forall id, id <= 2 -> w id = 1.
Lemma wire_line l : (match l with label _ => True | unary r | binary r _ => r<=1 end) ->
  Wire.size w (line_fields l) <= (match l with label _ => 20 | _ => 38 end) /\
  Wire.size w (Wire.raw (@type_for 0 l)) <= 11.
Proof.
  destruct l as [i|r|r []]; intros H;
  cbv [line_fields Wire.evidence Wire.raw Wire.index Wire.size fold_right List.app
    code_for type_for claim dup_type arr shift rename weak fin_match eq_rect];
  try pose proof (short 0 ltac:(lia)); try pose proof (short 1 ltac:(lia));
  try pose proof (short 2 ltac:(lia)); try pose proof (short r ltac:(lia)); try pose proof (wide i); lia.
Qed.
Lemma known_bounds {X} (f : X -> list Wire.field) b xs :
  (forall x, In x xs -> Wire.size w (f x) <= b) ->
  Wire.size w (flat_map f xs) <= b * length xs.
Proof. induction xs as [|x xs IH]; cbn [flat_map length]; intros K.
  - cbn [Wire.size fold_right]; lia.
  - rewrite Wire.size_app. specialize (IH (fun a h => K a (or_intror h))).
    specialize (K _ (or_introl eq_refl)); lia.
Qed.
Lemma rank_small r i c l : In l (lines r i c) -> l = unary r \/ exists b, l=binary r b.
Proof. induction c; cbn; intuition eauto. Qed.
Lemma small_proof pick p l : In l (proofs pick p) ->
  match l with label _ => True | unary r | binary r _ => r<=1 end.
Proof. induction p; cbn; intros H.
  - apply rank_small in H as [->|[b ->]]; lia.
  - apply in_app_iff in H as [H|H]; [apply rank_small in H as [->|[v ->]]; lia|exact (IHp H)].
Qed.
Theorem full_wire_bounds name p pick :
  36 + Wire.size w (payload name p pick) <= 72 + 40*cut_count p + 58*slot_count p /\
  forall l, In l (proofs pick p ++ public_fields name p) ->
    Wire.size w (Wire.raw (@type_for 0 l)) <= 11.
Proof.
  assert (Pub : forall l, In l (public_fields name p) -> exists i, l=label i).
  { intros l H. apply in_map_iff in H as [i [<- _]]; eauto. }
  split.
  - cbn [payload Wire.size fold_right]. rewrite rev_app_distr,flat_map_app,Wire.size_app.
    pose proof (wide (length (proofs pick p ++ public_fields name p))) as CountWidth.
    apply Nat.le_trans with (m:=36+16+
      (20*length (rev (public_fields name p)) + 38*length (rev (proofs pick p)))).
    + assert (B : Wire.size w (flat_map line_fields (rev (public_fields name p))) <=
        20*length (rev (public_fields name p))).
      { apply known_bounds. intros l H. apply in_rev in H. destruct (Pub _ H) as [i ->].
        apply (proj1 (wire_line (label i) I)). }
      assert (C : Wire.size w (flat_map line_fields (rev (proofs pick p))) <=
        38*length (rev (proofs pick p))).
      { apply known_bounds. intros l H. apply in_rev in H.
        pose proof (proj1 (wire_line _ (small_proof _ _ _ H))) as K. destruct l; lia. }
      lia.
    + rewrite !length_rev,proof_length. unfold public_fields. rewrite length_map,length_app,label_length.
      cbn [length]; lia.
  - intros l H. apply in_app_iff in H as [H|H].
    + exact (proj2 (wire_line _ (small_proof _ _ _ H))).
    + destruct (Pub _ H) as [i ->]. exact (proj2 (wire_line (label i) I)).
Qed.
End Widths.
Print Assumptions full_wire_bounds.

(** Canonical n-edge MM0 fixture: slot 0 is the seed and slot j proves atom j. *)
Fixpoint straight k := match k with 0 => seed 0 (first 0)
  | S j => edge (straight j) (S j) (first (S j)) end.
Definition straight_payload k := payload (S k) (straight k) (fun i => i).

Fixpoint vertices p := match p with seed a _ => a::nil | edge prev b _ => b::vertices prev end.
Fixpoint indices p := match p with seed _ c => listed c | edge prev _ c => listed c ++ indices prev end.
Fixpoint distinct_cuts p : Prop := match p with seed _ c => NoDup (listed c)
  | edge prev _ c => distinct_cuts prev /\ NoDup (listed c) end.
Lemma every_slot P c i : all_slots P c -> In i (listed c) -> P i.
Proof. induction c; cbn; intuition congruence. Qed.
Lemma slot_owner D p i : declared D p -> In i (indices p) ->
  exists h b, In b (vertices p) /\ D i=Some (h,b).
Proof.
  induction p as [a c|p IH b c]; cbn; intros H J.
  - exists None,a; split; [now left|exact (every_slot _ _ _ H J)].
  - destruct H as [P C]. apply in_app_iff in J as [J|J].
    + exists (Some (goal p)),b; split; [now left|exact (every_slot _ _ _ C J)].
    + destruct (IH P J) as [h [v [M E]]]. exists h,v; auto.
Qed.
Lemma no_twice {X} (xs ys : list X) : NoDup xs -> NoDup ys ->
  (forall x, In x xs -> ~In x ys) -> NoDup (xs++ys).
Proof. intros L R. induction L; cbn; intros K; [exact R|]. constructor.
  - rewrite in_app_iff; intros [M|M]; [contradiction|exact (K _ (or_introl eq_refl) M)].
  - apply IHL. intros x' J; apply K; now right. Qed.
Lemma distinct_slots D p : declared D p -> NoDup (vertices p) -> distinct_cuts p -> NoDup (indices p).
Proof.
  induction p as [a c|p IH b c]; cbn; intros P V C; [exact C|].
  destruct P as [P Q], C as [C E]. inversion V as [|? ? fresh V']; subst.
  apply no_twice; [exact E|now apply IH|].
  intros i L R. destruct (slot_owner _ _ _ P R) as [h [v [I K]]].
  pose proof (every_slot _ _ _ Q L) as J. change (D i=Some (Some (goal p),b)) in J. rewrite K in J. injection J as _ ->. contradiction.
Qed.
Lemma declared_cost D p pick : declared D p -> NoDup (vertices p) -> distinct_cuts p ->
  selected pick p -> forall d, (forall i r, D i=Some r -> i<d) ->
  cut_count p <= slot_count p /\ slot_count p <= d.
Proof.
  intros P V C S d N. split.
  - clear P V C. induction p as [a c|p IH b c]; cbn in *.
    + destruct S as [_ H]. destruct (listed c); cbn in *; [contradiction|lia].
    + destruct S as [P [_ H]]. specialize (IH P). destruct (listed c); cbn in *; [contradiction|lia].
  - assert (L : length (indices p) = slot_count p).
    { clear P V C S. induction p; cbn; rewrite ?length_app; lia. }
    rewrite <- L. rewrite <- (length_seq d 0). apply NoDup_incl_length.
    + exact (distinct_slots _ _ P V C).
    + intros i I. apply in_seq. destruct (slot_owner _ _ _ P I) as [h [b [_ E]]].
      specialize (N _ _ E); lia.
Qed.
Lemma words_per_line {n} l :
  1 + words (@code_for n l) + tokens (@type_for n l) <= 24 /\ tokens (@type_for n l) <= 7.
Proof. destruct l as [| |r []]; cbv; lia. Qed.
Lemma all_words ls : file_words (file_of ls) <= 1+24*length ls /\ longest (signature (file_of ls)) <= 7.
Proof. induction ls as [|l ls [F S]]; [cbn; lia|].
  cbn [length file_of file_words signature longest]. rewrite inline_size.
  destruct (@words_per_line (length ls) l); split; [lia|now apply Nat.max_lub]. Qed.
Theorem source_bounds w name D p pick d : (forall i, 1<=w i<=16) ->
  (forall i, i<=2 -> w i=1) -> declared D p -> NoDup (vertices p) -> distinct_cuts p ->
  selected pick p -> (forall i r, D i=Some r -> i<d) ->
  36 + Wire.size w (payload name p pick) <= 72+98*d /\
  file_words (emitted name p pick) <= 25+96*d /\ longest (signature (emitted name p pick)) <= 7.
Proof.
  intros W B P V C S N. destruct (declared_cost _ _ _ P V C S _ N) as [L A].
  destruct (full_wire_bounds w W B name p pick) as [F _].
  unfold emitted. destruct (all_words (proofs pick p ++ public_fields name p)) as [K M].
  assert (Len : length (proofs pick p ++ public_fields name p) = 1+2*cut_count p+2*slot_count p).
  { unfold public_fields. rewrite length_app,length_map,length_app,proof_length,label_length.
    cbn [length]; lia. }
  repeat split; first [exact M|lia].
Qed.
Print Assumptions source_bounds.

(** Abstract the arbitrary-model result over the actual model context. *)
Fixpoint close_term {n} (binder : forall m, Term nat m -> Term nat (S m) -> Term nat m)
  (G : Ctx nat n) : Term nat n -> Term nat 0 := match G with ε => fun t => t
  | G' & A => fun t => close_term binder G' (binder _ A t) end.
Fixpoint formed {n} (G : Ctx nat n) : Prop := match G with ε => True
  | G' & A => formed G' /\ exists r, G' ⊢ A ⇐ 𝓤 r end.
Lemma close_model {n} (G : Ctx nat n) t T : formed G -> G ⊢ t ⇐ T ->
  ε ⊢ close_term (@lam nat) G t ⇐ close_term (@Π nat) G T.
Proof. revert t T. induction G; intros t' T H K; [exact K|].
  destruct H as [P [r A]]. apply IHG; [exact P|now apply typ_λ with (ℓ:=r)]. Qed.
Corollary closed_entailment {g} (F : file g) D p : checked_file F -> matches F (statements p) ->
  declared D p -> exists ts, subjects (length (statements p)) F = Some ts /\
  forall n (G : Ctx nat n) A law, formed G -> (forall a, G ⊢ A a ⇐ 𝓤 0) ->
    (forall i r, D i=Some r -> G ⊢ law i ⇐ Ground.statement A r) ->
    ε ⊢ close_term (@lam nat) G (interpret A law p ts) ⇐ close_term (@Π nat) G (A (goal p)).
Proof. intros K M P. destruct (stock_all_models _ _ _ K M P) as [ts [E S]].
  exists ts; split; [exact E|]. intros. apply close_model; auto. Qed.
Print Assumptions closed_entailment.

(** Connect the choices to the retained MM0 trace. Completeness of an incoming
    group only says which declarations are available; an empty group is legal. *)
Section Source.
Context {g : nat} (D : Fin g -> option Ground.row).
Definition incoming h a c := forall i h', D i=Some (h',a) ->
  h'=h /\ has_first c /\ In (Wire.index i) (listed c).
Fixpoint covers p := match p with seed a c => incoming None a c
  | edge prev b c => covers prev /\ incoming (Some (goal prev)) b c end.
Fixpoint citations {a} (q : Ground.trace D (@Ground.none_at 0) a) (b : nat) : nat :=
  match q with Ground.hyp _ _ _ _ _ => 0
  | Ground.fact _ _ i _ _ => Wire.index i
  | Ground.use _ _ i _ to _ sub => if Nat.eqb b to then Wire.index i else citations sub b end.
Fixpoint source_value {n a} (law : nat -> Term nat n) (q : Ground.trace D (@Ground.none_at 0) a) :=
  match q with Ground.hyp _ _ _ _ _ => 𝓤 0
  | Ground.fact _ _ i _ _ => law (Wire.index i)
  | Ground.use _ _ i _ _ _ sub => law (Wire.index i) $ source_value law sub end.

Lemma change_pick {n} (law : nat -> Term nat n) f h p :
  (forall i, In i (vertices p) -> f i=h i) -> selected f p ->
  selected h p /\ source_term law f p = source_term law h p.
Proof. induction p as [a c|p IH b c]; cbn; intros E S.
  - now rewrite <- (E a (or_introl eq_refl)).
  - destruct S as [P C]. destruct (IH (fun i J => E i (or_intror J)) P) as [K R].
    rewrite <- (E b (or_introl eq_refl)),R. auto. Qed.

Theorem replay_choices {n a} (law : nat -> Term nat n) (q : Ground.trace D (@Ground.none_at 0) a) :
  forall p, a=goal p -> covers p -> NoDup (vertices p) ->
    selected (citations q) p /\ source_term law (citations q) p = source_value law q.
Proof.
  induction q as [x a X|i a F|i a b E q IH]; intros p K H N; [discriminate| |].
  - destruct p as [v c|p v c]; cbn in K; subst v.
    + destruct (H _ _ F) as [_ [C J]]. cbn; auto.
    + destruct H as [_ I]. destruct (I _ _ F) as [B _]. discriminate.
  - destruct p as [v c|p v c]; cbn in K; subst v.
    + destruct (H _ _ E) as [B _]. discriminate.
    + destruct H as [P I]. destruct (I _ _ E) as [K [C J]]. injection K as K.
      inversion N as [|? ? fresh V]; subst. destruct (IH _ eq_refl P V) as [S R].
      set (f := fun z => if Nat.eqb z b then Wire.index i else citations q z).
      assert (A : forall z, In z (vertices p) -> citations q z = f z).
      { intros z Z; unfold f. destruct (Nat.eqb_spec z b); [subst; contradiction|reflexivity]. }
      destruct (change_pick law _ _ _ A S) as [S' R'].
      change ((selected f p /\ has_first c /\ In (f b) (listed c)) /\
        law (f b) $ source_term law f p = law (Wire.index i) $ source_value law q).
      assert (B : f b=Wire.index i) by (unfold f; now rewrite Nat.eqb_refl).
      rewrite B, <-R', R; auto.
Qed.
Theorem trace_fidelity {n a} name A (law : nat -> Term nat n) (q : Ground.trace D (@Ground.none_at 0) a) p :
  a=goal p -> covers p -> NoDup (vertices p) ->
  let F := emitted name p (citations q) in
  checked_file F /\ matches F (statements p) /\ exists ts,
    subjects (length (statements p)) F = Some ts /\ interpret A law p ts ↠ᵝ source_value law q.
Proof. intros E C N. destruct (replay_choices law q p E C N) as [S V].
  destruct (emitted_public name _ _ S) as [K M].
  destruct (emitted_fidelity name _ _ A law S) as [ts [R B]]. cbn zeta.
  repeat split; try assumption. exists ts; split; [exact R|now rewrite <-V]. Qed.
End Source.
Print Assumptions trace_fidelity.

Lemma straight_counts k : cut_count (straight k)=S k /\ slot_count (straight k)=S k.
Proof. induction k as [|k [C A]]; cbn; lia. Qed.
Theorem all_chain_lengths w k : (forall i, 1<=w i<=16) -> (forall i, i<=2 -> w i=1) ->
  let p:=straight k in let pick:=fun i:nat => i in
  checked_file (emitted (S k) p pick) /\ matches (emitted (S k) p pick) (statements p) /\
  36 + Wire.size w (straight_payload k) <= 72+98*(S k) /\
  forall l, In l (proofs pick p ++ public_fields (S k) p) -> Wire.size w (Wire.raw (@type_for 0 l)) <= 11.
Proof. intros W B. cbn zeta.
  assert (Selected : selected (fun i:nat => i) (straight k)) by (induction k; cbn; intuition).
  destruct (emitted_public (S k) _ _ Selected). destruct (straight_counts k).
  destruct (full_wire_bounds w W B (S k) (straight k) (fun i=>i)).
  unfold straight_payload; repeat split; first [assumption|lia]. Qed.
Print Assumptions all_chain_lengths.
