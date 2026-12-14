From Stdlib Require Import List PeanoNat Bool.
Import ListNotations.

(** Projection of the MMB conversion stack. [owed] guards everything below
    it. A cut ticket cannot reach the heap until the guard is discharged. *)
Definition pair := (nat*nat)%type.
Inductive cell := owed (p:pair) | ticket (p:pair).
Inductive cmd := refl | sym | cong | unfold_ (middle:nat) | cut | save | keep | use_ (slot:nat).
Definition same (p q:pair) := Nat.eqb (fst p) (fst q) && Nat.eqb (snd p) (snd q).
Lemma same_ok p q : same p q=true -> p=q.
Proof. destruct p,q; unfold same; cbn; rewrite andb_true_iff,!Nat.eqb_eq; intuition congruence. Qed.

Section Run.
Variable children: nat->nat->option (list pair).
Variable matches: nat->nat->bool.
Definition step (c:cmd) (s:list cell) (h:list pair) : option (list cell*list pair) :=
  match c,s with
  | refl,owed (a,b)::tl=>if Nat.eqb a b then Some (tl,h) else None
  | sym,owed (a,b)::tl=>Some (owed (b,a)::tl,h)
  | cong,owed (a,b)::tl=>match children a b with
    | Some ps=>Some (map owed ps++tl,h) | None=>None end
  | unfold_ m,owed (a,b)::tl=>if matches a m then Some (owed (m,b)::tl,h) else None
  | cut,owed p::tl=>Some (owed p::ticket p::tl,h)
  | save,ticket p::tl=>Some (tl,h++[p])
  | keep,ticket p::tl=>Some (s,h++[p])
  | use_ i,owed p::tl=>match nth_error h i with
    | Some q=>if same p q then Some (tl,h) else None | None=>None end
  | _,_=>None end.
Fixpoint run cs s h := match cs with []=>Some (s,h) | c::r=>
  match step c s h with Some (s',h')=>run r s' h' | None=>None end end.

Variable Eq:nat->nat->Prop.
Hypotheses (R:forall a,Eq a a) (S:forall a b, Eq a b -> Eq b a)
  (T:forall a b c, Eq a b -> Eq b c -> Eq a c).
Definition holds (p:pair) := Eq (fst p) (snd p).
Hypotheses (C:forall a b ps,children a b=Some ps -> Forall holds ps -> Eq a b)
  (U:forall a m,matches a m=true -> Eq a m).
Fixpoint guarded s : Prop := match s with []=>True
  | owed p::tl=>holds p -> guarded tl | ticket p::tl=>holds p /\ guarded tl end.
Lemma guard_children ps tl : (Forall holds ps -> guarded tl) -> guarded (map owed ps++tl).
Proof. induction ps; cbn; intros H; [apply H;constructor|intro A; apply IHps; intro P; apply H; now constructor]. Qed.
Lemma step_sound c s h t g : guarded s -> Forall holds h -> step c s h=Some (t,g) ->
  guarded t /\ Forall holds g.
Proof.
  destruct c; destruct s as [|[p|p] tl]; try discriminate; destruct p as [a b]; cbn [step guarded]; intros H F E.
  - destruct (a=?b) eqn:B; [|discriminate]. apply Nat.eqb_eq in B; subst b. injection E as <- <-; split; auto; apply H,R.
  - injection E as <- <-; split; auto; intro V; apply H,S,V.
  - destruct (children a b) as [ps|] eqn:J; [|discriminate]. injection E as <- <-.
    split; auto; apply guard_children; intro P; apply H; eapply C; eassumption.
  - destruct (matches a middle) eqn:M; [|discriminate]. injection E as <- <-; split; auto.
    intro B; apply H; eapply T; [apply U; exact M|exact B].
  - injection E as <- <-; split; auto; intro B; split; auto.
  - injection E as <- <-; split; [apply H|]. apply Forall_app; split; [exact F|constructor;[apply H|constructor]].
  - injection E as <- <-; split; [exact H|]. apply Forall_app; split; [exact F|constructor;[apply H|constructor]].
  - destruct (nth_error h slot) as [q|] eqn:I; [|discriminate].
    destruct (same (a,b) q) eqn:B; [|discriminate]. apply same_ok in B; subst q.
    injection E as <- <-; split; auto; apply H. apply Forall_forall with (x:=(a,b)) in F; [exact F|now apply nth_error_In in I].
Qed.
Theorem run_sound cs s h t g : guarded s -> Forall holds h -> run cs s h=Some (t,g) ->
  guarded t /\ Forall holds g.
Proof.
  revert s h; induction cs; cbn; intros s h H F E; [injection E as <- <-;auto|].
  destruct (step a s h) as [[m k]|] eqn:A; [|discriminate].
  destruct (step_sound _ _ _ _ _ H F A); now apply (IHcs m k).
Qed.
Theorem discharged cs p h : run cs [owed p;ticket p] []=Some ([ticket p],h) -> holds p.
Proof. intro E. assert (G:guarded [owed p;ticket p]) by (cbn;tauto).
  destruct (run_sound _ _ _ _ _ G (Forall_nil _) E) as [[P _] _]; exact P. Qed.
End Run.
Print Assumptions step_sound.
Print Assumptions discharged.

(** Extraction control: two identical obligations under a binary constructor.
    The second can cite the first only after its cut reaches the saved heap. *)
Definition control (words:list nat) :=
  let parts a b:=if (a=?3) && (b=?4) then Some [(0,1);(0,1)] else None in
  let delta a b:=(a=?0) && (b=?1) in
  let decode x:=match x with 0=>refl | 1=>sym | 2=>cong | 3=>unfold_ 1
    | 4=>cut | 5=>save | 6=>keep | S (S (S (S (S (S (S i))))))=>use_ i end in
  match run parts delta (map decode words) [owed (3,4);ticket (3,4)] [] with
  | Some ([ticket p],_)=>same p (3,4) | _=>false end.
