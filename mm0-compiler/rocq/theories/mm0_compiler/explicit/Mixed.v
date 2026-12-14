From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk.MM0Compiler.Explicit Require GroundCallWire ConversionMachine Symbolic.
Import ListNotations.

(** Expression IDs refer to the current declaration's shared syntax arena.
    A proof records the source's choice of hypothesis, callee and operands.
    Neither an owed equality nor a completed ticket is a proof of a formula. *)
Inductive witness := premise (index:nat) | apply_rule (callee:nat) (actuals:list nat) (proofs:list witness).
Inductive cell := expr (id:nat) | proof (id:nat) (p:witness)
                | owed (a b:nat) | ticket (a b:nat).
Definition pair := (nat*nat)%type.
Definition port (p:pair) := owed (fst p) (snd p).
Definition value (p:nat*witness) := proof (fst p) (snd p).
Definition stash (keep:bool) (x:cell) h := if keep then h++[x] else h.
Inductive command := term (keep:bool) (head:nat) | dummy (sort:nat) | ref (index:nat)
  | hyp | invoke (keep:bool) (rule:nat) | cast | refl | sym | cong | unfold_ | cut | store | save.

(** The source checks exact syntax at theorem boundaries. The recipient
    obtains this comparison from a stock-checked arrow between two tags. *)
Record operations := Ops {
  construct : nat->list nat->nat->Prop;
  allocate : nat->nat->nat->Prop;
  application : nat->list nat->list nat->nat->Prop;
  same_sort : nat->nat->Prop;
  children : nat->nat->option (list pair);
  matches : nat->nat->bool
}.
Definition state := (list cell * list cell * nat)%type.
Inductive event := idle | push_proof | assumption (a b:nat)
  | call (offered expected:list nat) (a b:nat) | transport (a b:nat).
Definition effect e := match e with
  | push_proof=>(0,true) | call xs _ _ _=>(length xs,true)
  | transport _ _=>(1,true) | _=>(0,false) end.
Definition links e := match e with assumption a b=>[(a,b)]
  | call xs ys a b=>combine xs ys++[(a,b)] | _=>[] end.

Section Steps.
Variable O:operations.
Variable hs:list nat.
Variable link:nat->nat->Prop.
Inductive step : state -> command -> event -> state -> Prop :=
| build s h k keep f args e : construct O f args e ->
  step (map expr (rev args)++s,h,k) (term keep f) idle
       (expr e::s,stash keep (expr e) h,k)
| fresh s h k z e : allocate O z (length h) e ->
  step (s,h,k) (dummy z) idle (expr e::s,h++[expr e],k)
| ref_expr s h k i e : nth_error h i=Some (expr e) ->
  step (s,h,k) (ref i) idle (expr e::s,h,k)
| ref_proof s h k i e p : nth_error h i=Some (proof e p) ->
  step (s,h,k) (ref i) push_proof (proof e p::s,h,k)
| ref_ticket s h k i a b : nth_error h i=Some (ticket a b) ->
  step (owed a b::s,h,k) (ref i) idle (s,h,k)
| hypothesis s h k a b : nth_error hs k=Some b -> link a b ->
  step (expr a::s,h,k) hyp (assumption a b) (s,h++[proof a (premise k)],S k)
| theorem s h k keep i args ps expected a b :
  application O i args expected b -> Forall2 link (map fst ps) expected -> link a b ->
  let p:=proof a (apply_rule i args (map snd ps)) in
  step (expr a::map expr (rev args)++map value (rev ps)++s,h,k) (invoke keep i)
       (call (map fst ps) expected a b) (p::s,stash keep p h,k)
| conversion s h k p a b : same_sort O a b ->
  step (proof b p::expr a::s,h,k) cast (transport b a) (owed a b::proof a p::s,h,k)
| reflexive s h k a : step (owed a a::s,h,k) refl idle (s,h,k)
| symmetric s h k a b : step (owed a b::s,h,k) sym idle (owed b a::s,h,k)
| congruent s h k a b ps : children O a b=Some ps ->
  step (owed a b::s,h,k) cong idle (map port ps++s,h,k)
| unfolding s h k a b m : matches O a m=true ->
  step (expr m::owed a b::s,h,k) unfold_ idle (owed m b::s,h,k)
| cutting s h k a b : step (owed a b::s,h,k) cut idle (owed a b::ticket a b::s,h,k)
| storing s h k a b : step (ticket a b::s,h,k) store idle (s,h++[ticket a b],k)
| keeping s h k x : (forall a b,x<>owed a b) ->
  step (x::s,h,k) save idle (x::s,h++[x],k).
Inductive run : state -> list (command*event) -> state -> Prop :=
| stop x : run x [] x
| next x c e y tl z : step x c e y -> run y tl z -> run x ((c,e)::tl) z.
End Steps.

Lemma reverse2 {A B} (R:A->B->Prop) a b : Forall2 R a b -> Forall2 R (rev a) (rev b).
Proof. induction 1; cbn; [constructor|apply Forall2_app; auto; now constructor]. Qed.
Lemma paired (L:nat->nat->Prop) a b : Forall2 L a b ->
  Forall (fun p:pair=>L (fst p) (snd p)) (combine a b).
Proof. induction 1; cbn; constructor; auto. Qed.
Lemma lift_pairs (L K:nat->nat->Prop) a b : Forall2 L a b ->
  (forall x y,L x y -> K x y) -> Forall2 K a b.
Proof. induction 1; intros; constructor; auto. Qed.
Lemma same_list (a b:list nat) : Forall2 eq a b -> a=b.
Proof. induction 1; congruence. Qed.
Lemma step_links O hs L x c e y : step O hs L x c e y ->
  Forall (fun p:pair=>L (fst p) (snd p)) (links e).
Proof. destruct 1; cbn [links]; try constructor; auto.
  apply Forall_app; split; [|now constructor]. now apply paired. Qed.

Lemma links_change O hs (L K:nat->nat->Prop) x c e y : step O hs L x c e y ->
  (forall a b, L a b -> K a b) -> step O hs K x c e y.
Proof. intros E F; destruct E; try solve [econstructor; eauto].
  apply theorem with (expected:=expected); auto. eauto using lift_pairs. Qed.
Lemma run_change O hs (L K:nat->nat->Prop) x cs y : run O hs L x cs y ->
  (forall a b,L a b -> K a b) -> run O hs K x cs y.
Proof. intros R H; induction R; [constructor|econstructor; eauto using links_change]. Qed.

Fixpoint depth s := match s with []=>0 | proof _ _::tl=>S (depth tl) | _::tl=>depth tl end.
Definition height (st:state) := depth (fst (fst st)).
Lemma prefix_expr xs s : depth (map expr xs++s)=depth s.
Proof. induction xs; cbn; auto. Qed.
Lemma prefix_ports xs s : depth (map port xs++s)=depth s.
Proof. induction xs as [|[a b] xs IH]; cbn; auto. Qed.
Lemma prefix_proofs xs s : depth (map value xs++s)=length xs+depth s.
Proof. induction xs as [|[a p] xs IH]; cbn; auto. Qed.
Lemma start_height m n cs k : m=n -> GroundCallWire.stack_run n cs k -> GroundCallWire.stack_run m cs k.
Proof. now intros ->. Qed.
Theorem proof_projection O hs L st cs final : run O hs L st cs final ->
  GroundCallWire.stack_run (height st) (map (fun c=>effect (snd c)) cs) (height final).
Proof.
  induction 1; [constructor|]. cbn [map snd].
  destruct H; unfold height in *; cbn [fst effect depth] in *;
    rewrite ?prefix_expr,?prefix_proofs,?prefix_ports,?length_rev,?length_map in *.
  all: eapply GroundCallWire.next; [lia|]; eapply start_height; [|exact IHrun]; cbn; lia.
Qed.

Section Meaning.
Variable O:operations.
Variable hs:list nat.
Variable E:nat->nat->Prop.
Variable V:nat->witness->Prop.
Hypotheses (er:forall a,E a a) (es:forall a b,E a b -> E b a)
  (et:forall a b c,E a b -> E b c -> E a c)
  (cc:forall a b ps, children O a b=Some ps -> Forall (fun p:pair=>E (fst p) (snd p)) ps -> E a b)
  (dd:forall a m, matches O a m=true -> E a m)
  (conv:forall a b p,same_sort O a b -> E a b -> V b p -> V a p)
  (given_hyp:forall i e,nth_error hs i=Some e -> V e (premise i))
  (given_call:forall i args ps b ws, application O i args ps b -> Forall2 V ps ws ->
    V b (apply_rule i args ws)).
Definition saved x := match x with
  | expr _=>True | proof e p=>V e p | ticket a b=>E a b | owed _ _=>False end.
Fixpoint guarded s : Prop := match s with
  | []=>True | owed a b::tl=>E a b -> guarded tl | x::tl=>saved x /\ guarded tl end.
Definition safe (st:state) := guarded (fst (fst st)) /\ Forall saved (snd (fst st)).
Lemma safe_keep x s h : (forall a b,x<>owed a b) -> guarded (x::s) -> Forall saved h ->
  Forall saved (h++[x]).
Proof. intros N H F; apply Forall_app; split; [exact F|]. constructor; [|constructor].
  destruct x; cbn in H; intuition; exfalso; eapply N; reflexivity. Qed.
Lemma guarded_expr xs s : guarded (map expr xs++s) <-> guarded s.
Proof. induction xs; cbn; intuition. Qed.
Lemma guarded_proofs xs s : guarded (map value xs++s) ->
  Forall2 V (map fst xs) (map snd xs) /\ guarded s.
Proof. induction xs as [|[a p] xs IH]; cbn; [auto using Forall2_nil|].
  intros [A H]; destruct (IH H); split; auto; now constructor. Qed.
Lemma guarded_owed xs s : (Forall (fun p:pair=>E (fst p) (snd p)) xs -> guarded s) ->
  guarded (map port xs++s).
Proof. induction xs as [|[a b] xs IH]; cbn; intros H; [apply H;constructor|intro A; apply IH; intro F;apply H;now constructor]. Qed.
Lemma append_saved h (x:cell) keep : Forall saved h -> saved x -> Forall saved (stash keep x h).
Proof. intros H X; destruct keep; [apply Forall_app; split; auto|exact H]. Qed.
Theorem step_preserves st c e final : step O hs eq st c e final -> safe st -> safe final.
Proof.
  intro H; destruct H; unfold safe; cbn [fst]; intros [G F].
  - apply guarded_expr in G; split; [now split|apply append_saved; auto; exact I].
  - split; [now split|]. apply Forall_app; split; auto; constructor; [exact I|constructor].
  - split; auto; now split.
  - apply nth_error_In in H. apply (proj1 (Forall_forall _ _) F) in H; split; auto; now split.
  - apply nth_error_In in H. apply (proj1 (Forall_forall _ _) F) in H; split; auto; apply G,H.
  - subst b; split; [exact (proj2 G)|]. apply Forall_app; split; auto; constructor; [apply given_hyp,H|constructor].
  - subst b. assert (Q:map fst ps=expected) by (now apply same_list). subst expected.
    destruct G as [_ G]. apply guarded_expr in G. apply guarded_proofs in G as [A B]; rewrite !map_rev in A.
    apply reverse2 in A; rewrite !rev_involutive in A.
    assert (K:V a (apply_rule i args (map snd ps))) by (apply (given_call i args (map fst ps) a); auto).
    split; [now split|apply append_saved; auto].
  - destruct G as [Vb [_ G]]; split; auto. cbn; intro Q; split; auto; eapply conv; eauto.
  - split; auto; apply G,er.
  - split; auto; cbn; intro H; apply G,es,H.
  - split; auto; apply guarded_owed; intro Hs; apply G; eapply cc; eauto.
  - split; auto; destruct G as [_ G]; cbn; intro M; apply G; eapply et; [eapply dd|];eauto.
  - split; auto; cbn; intro Q; split; auto.
  - destruct G as [P Q]; split; auto. apply Forall_app; split; auto.
  - split; auto; eapply safe_keep; eauto.
Qed.
Theorem run_preserves st cs final : run O hs eq st cs final -> safe st -> safe final.
Proof. induction 1; eauto using step_preserves. Qed.
End Meaning.
Print Assumptions proof_projection.
Print Assumptions run_preserves.

Lemma unpair (L K:nat->nat->Prop) xs ys : Forall2 L xs ys ->
  Forall (fun p:pair=>K (fst p) (snd p)) (combine xs ys) -> Forall2 K xs ys.
Proof. induction 1; intro F;constructor; inversion F; auto. Qed.
Lemma step_evidence O hs (L K:nat->nat->Prop) x c e y : step O hs L x c e y ->
  Forall (fun p:pair=>K (fst p) (snd p)) (links e) -> step O hs K x c e y.
Proof. destruct 1; cbn [links];intro F;try solve [econstructor;eauto].
  - apply hypothesis with (b:=b);[assumption|inversion F;auto].
  - apply Forall_app in F as [P Q]. eapply theorem;[exact H|eapply unpair;eauto|inversion Q;auto].
Qed.
Lemma run_evidence O hs (L K:nat->nat->Prop) x cs y : run O hs L x cs y ->
  Forall (fun p:pair=>K (fst p) (snd p)) (flat_map (fun op=>links (snd op)) cs) -> run O hs K x cs y.
Proof. induction 1;cbn;intro F;[constructor|apply Forall_app in F as [P Q];econstructor;eauto using step_evidence]. Qed.
