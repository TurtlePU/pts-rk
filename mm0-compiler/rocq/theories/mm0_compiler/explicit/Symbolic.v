From Stdlib Require Import List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.ExplicitPTS Require Import Judgment TheoremFile.
From PTSrk.Combinatory Require NativeCanonicity.
From PTSrk.MM0Compiler.Explicit Require Import Sharing.
From PTSrk.MM0Compiler.Explicit Require GroundCalls ChainCuts Chain.


(** The recipient can distinguish any pair of expression tags even in a
    prefix full of arbitrary, well-typed private proofs. *)
Definition live : Term nat 0 := arr (𝓤 0) (𝓤 0).
Definition dead := NativeCanonicity.NativeCanonicity.Void.
Definition color_type (b : bool) := if b then live else dead.
Lemma color_sorted b : @typ nat RankSorts 0 ε (color_type b) (𝓤 1).
Proof.
  destruct b; cbn [color_type].
  - exact (GroundCalls.arrow_sort ε _ _ 0 0 (typ_𝓤 0 0 eq_refl) (typ_𝓤 0 0 eq_refl)).
  - unfold dead, NativeCanonicity.NativeCanonicity.Void.
    eapply typ_Π with (ℓₜ:=0) (ℓᵤ:=0); [apply typ_𝓤; reflexivity|exact (@typ_var nat RankSorts _ _ fzero)|reflexivity].
Qed.
Definition flexible {g} (F : file g) (mark : Fin g -> option nat) :=
  forall color : nat -> bool, exists σ : Fin g -> Term nat 0,
    Morphisms.TypedSub (signature F) ε σ /\
    forall i k, mark i = Some k -> σ i = color_type (color k).
Lemma empty_flexible : flexible empty_file (fun _ => None).
Proof.
  intros c. exists (fun _ => live). split; [intros i; inversion i|discriminate].
Qed.
Lemma ordinary_flexible {g} (F : file g) mark c T :
  flexible F mark -> checked_file (entry F c T) ->
  flexible (entry F c T) (fin_match None mark).
Proof.
  intros H K color. destruct (H color) as [s [S M]].
  destruct (GroundCalls.checked_body_in_model F c T ε s K S) as [e [_ E]].
  exists (fin_match (replace s (erase e)) s); split.
  - now apply GroundCalls.extend_model.
  - intros i; dependent elimination i; cbn; [discriminate|apply M].
Qed.
Lemma tag_flexible {g} (F : file g) mark c label :
  flexible F mark -> flexible (entry F c (𝓤 1)) (fin_match (Some label) mark).
Proof.
  intros H color. destruct (H color) as [s [S M]].
  exists (fin_match (color_type (color label)) s); split.
  - apply GroundCalls.extend_model; [exact S|apply color_sorted].
  - intros i; dependent elimination i; cbn; [intros k E; now injection E as <-|apply M].
Qed.
Inductive marked : forall {g}, file g -> (Fin g->option nat) -> Prop :=
| mark_empty : marked empty_file (fun _=>None)
| mark_plain {g} (F:file g) m c T : marked F m ->
    marked (entry F c T) (fin_match None m)
| mark_type {g} (F:file g) m c k : marked F m ->
    marked (entry F c (𝓤 1)) (fin_match (Some k) m).
Lemma marked_flexible {g} (F:file g) m : marked F m -> checked_file F -> flexible F m.
Proof. induction 1; intro C.
  - apply empty_flexible.
  - apply ordinary_flexible; [apply IHmarked; exact (proj1 C)|exact C].
  - apply tag_flexible, IHmarked; exact (proj1 C).
Qed.
Lemma tag_in_signature {g} (F:file g) m : marked F m ->
  forall i k, m i=Some k -> signature F !! i=𝓤 1.
Proof.
  induction 1; intros i k' E; dependent elimination i; cbn in *; try discriminate; try reflexivity.
  all: unfold shift; rewrite (IHmarked _ _ E); reflexivity.
Qed.
Definition tag_code {g} : compact g g := pi g (sort g 0) (sort g 0).
Definition port_code {g} (i:Fin g) : compact g g :=
  lambda g (atom g i) (var (fsucc i)) (atom g fzero).
Lemma tag_entry_checks {g} (F:file g) : checked_file F -> checked_file (entry F tag_code (𝓤 1)).
Proof. intro C; split; [exact C|]. eexists; split; [reflexivity|]. cbn; eauto 8. Qed.
Theorem matching_port_checks {g} (F:file g) m i k :
  marked F m -> m i=Some k -> checked_file F ->
  checked_file (entry F (port_code i) (arr (var i) (var i))).
Proof.
  intros M I C; split; [exact C|]. eexists; split; [reflexivity|].
  cbn. split; [exists 1; symmetry; exact (tag_in_signature _ _ M _ _ I)|].
  now split.
Qed.
Print Assumptions matching_port_checks.
Theorem stock_port_rigid {g} (F : file g) mark c i j a b :
  flexible F mark -> mark i=Some a -> mark j=Some b ->
  checked_file (entry F c (arr (var i) (var j))) -> a=b.
Proof.
  intros Flex I J K. destruct (Nat.eq_dec a b) as [E|N]; [exact E|exfalso].
  destruct (Flex (Nat.eqb a)) as [s [S M]].
  destruct (GroundCalls.checked_body_in_model _ _ _ _ s K S) as [e [_ E]].
  rewrite ChainCuts.replace_arr in E; cbn in E.
  rewrite (M i a I), (M j b J), Nat.eqb_refl in E.
  apply Nat.eqb_neq in N. rewrite N in E.
  pose proof (GroundCalls.ident_type ε (𝓤 0) 0 (typ_𝓤 0 0 eq_refl)) as X.
  exact (NativeCanonicity.NativeCanonicity.void_empty _ (Chain.call _ _ _ _ _ E X)).
Qed.
Print Assumptions stock_port_rigid.

(** Run a deduplicated statement once in each algebra. Earlier node numbers
    denote shared values. A saved reference is a lookup, never a subtree. *)
Inductive node := param (i:nat) | op (head:nat) (children:list nat).
Definition build {X} (arg:nat->X) (apply_:nat->list X->X)
    (prior:list X) (v:node) : X :=
  match v with param i => arg i
  | op f xs => apply_ f (map (fun i => nth i prior (arg 0)) xs) end.
Fixpoint walk {X} (arg:nat->X) (apply_:nat->list X->X) (prior:list X) ns :=
  match ns with nil => prior
  | v::tl => walk arg apply_ (build arg apply_ prior v::prior) tl end.

(** Earlier slots are addressed newest-first here. The executable numbers
    slots from the beginning instead. *)
Section Substitution.
Context {X Y:Type} (den:X->Y) (arg:nat->X) (opX:nat->list X->X)
  (opY:nat->list Y->Y).
Hypothesis operation : forall f xs, den (opX f xs)=opY f (map den xs).
Lemma read_map xs i d : den (nth i xs d)=nth i (map den xs) (den d).
Proof. revert i; induction xs; intros []; cbn; auto. Qed.
Lemma build_map xs v :
  den (build arg opX xs v)=build (fun i=>den (arg i)) opY (map den xs) v.
Proof. destruct v as [i|f is]; cbn; [reflexivity|]. rewrite operation,map_map.
  f_equal. apply map_ext. intro i. apply read_map. Qed.
Theorem substitution_commutes ns xs :
  map den (walk arg opX xs ns)=walk (fun i=>den (arg i)) opY (map den xs) ns.
Proof. revert xs; induction ns; intros; cbn; [reflexivity|].
  rewrite IHns; cbn; now rewrite build_map. Qed.
End Substitution.
Print Assumptions substitution_commutes.

(** A schema uses only its statement's nodes. Inputs and results of an
    actual call are expressed in the caller's algebra. *)
Record clause := Clause { formal_sorts:list nat; program:list node; premises:list nat; conclusion:nat }.
Definition instance {X} (arg:nat->X) ops (r:clause) :=
  let vs:=walk arg ops nil (program r) in
  (map (fun i=>nth i vs (arg 0)) (premises r), nth (conclusion r) vs (arg 0)).
Theorem instance_natural {X Y} (den:X->Y) arg ops alg r :
  (forall f xs, den (ops f xs)=alg f (map den xs)) ->
  let '(ps,b):=instance arg ops r in
  (map den ps,den b)=instance (fun i=>den (arg i)) alg r.
Proof.
  intro H. unfold instance.
  pose proof (substitution_commutes den arg ops alg H (program r) nil) as E.
  cbn in E. rewrite <-E, map_map. f_equal.
  - apply map_ext. intro i. apply read_map.
  - apply read_map.
Qed.
Print Assumptions instance_natural.

(** A finite caller need not contain every imaginable application. Only
    successful dictionary lookups enter the soundness argument. *)
Fixpoint lookup_walk (args:nat->nat) (find:nat->list nat->option nat) prior ns :=
  match ns with nil=>Some prior | v::rest=>
    match (match v with param i=>Some (args i)
           | op f xs=>find f (map (fun i=>nth i prior (args 0)) xs) end) with
    | None=>None | Some x=>lookup_walk args find (x::prior) rest end end.
Lemma lookup_sound {X} (den:nat->X) args find alg :
  (forall f xs v, find f xs=Some v -> den v=alg f (map den xs)) ->
  forall ns prior out, lookup_walk args find prior ns=Some out ->
  map den out=walk (fun i=>den (args i)) alg (map den prior) ns.
Proof.
  intro H. induction ns as [|v ns IH]; intros prior out; cbn; [now intros [= <-]|].
  destruct v as [i|f xs]; cbn.
  - apply (IH (args i::prior)).
  - destruct (find f _) as [k|] eqn:E; [|discriminate].
    intros Run. rewrite (IH _ _ Run). cbn. rewrite (H _ _ _ E),map_map.
    f_equal. f_equal. f_equal. apply map_ext. intro i. apply read_map.
Qed.
Lemma walk_extends {X} (arg:nat->X) alg ns prior :
  exists prefix, walk arg alg prior ns=prefix++prior.
Proof. revert prior. induction ns; intro prior; [exists nil; reflexivity|].
  cbn. destruct (IHns (build arg alg prior a::prior)) as [p ->].
  exists (p++(build arg alg prior a::nil)). now rewrite <-app_assoc.
Qed.
Section Completeness.
Context {X:Type} (den:nat->X) (args:nat->nat) (alg:nat->list X->X)
  (find:nat->list nat->option nat) (resident:X->Prop).
Hypothesis dictionary : forall f xs v, find f xs=Some v -> den v=alg f (map den xs).
Hypothesis indexed : forall f xs, resident (alg f (map den xs)) -> exists v, find f xs=Some v.
Local Abbreviation eval := (walk (fun i=>den (args i)) alg).
Lemma lookup_complete ns ids : Forall resident (eval (map den ids) ns) ->
  exists vs, lookup_walk args find ids ns=Some vs.
Proof.
  revert ids. induction ns as [|v ns IH]; intros ids H; [now exists ids|].
  destruct v as [i|f is]; cbn in *.
  - apply (IH (args i::ids) H).
  - set (kids:=map (fun i=>nth i ids (args 0)) is).
    assert (E:map den kids=map (fun i=>nth i (map den ids) (den (args 0))) is).
    { unfold kids. rewrite map_map. apply map_ext. intro; apply read_map. }
    rewrite <-E in H. destruct (walk_extends (fun i=>den (args i)) alg ns (alg f (map den kids)::map den ids)) as [p P].
    assert (R:resident (alg f (map den kids))). {
      rewrite P in H; apply Forall_app in H as [_ J]. now inversion J. }
    destruct (indexed _ _ R) as [v V]. fold kids. rewrite V.
    apply (IH (v::ids)); cbn; now rewrite (dictionary _ _ _ V).
Qed.
(** Every node collected from a schema is a subexpression of at least one
    premise or the conclusion. A concrete caller DAG is closed under children. *)
Inductive beneath : X->X->Prop :=
| root x : beneath x x
| child x f vs y : In y vs -> beneath x y -> beneath x (alg f vs).
Hypothesis closed_children : forall f vs, resident (alg f vs) -> Forall resident vs.
Lemma below_resident x y : beneath x y -> resident y -> resident x.
Proof. induction 1; auto. intro R. apply IHbeneath.
  exact ((proj1 (Forall_forall _ _) (closed_children _ _ R)) _ H). Qed.
Theorem matching_roots_suffice ns ids roots : Forall resident roots ->
  (forall v, In v (eval (map den ids) ns) -> exists r, In r roots /\ beneath v r) ->
  exists vs, lookup_walk args find ids ns=Some vs.
Proof.
  intros R Reach. apply lookup_complete, Forall_forall. intros x H.
  destruct (Reach x H) as [r [I B]]. apply (below_resident _ _ B).
  exact ((proj1 (Forall_forall _ _) R) r I).
Qed.
End Completeness.
Print Assumptions matching_roots_suffice.
Definition linked a b := exists g (F:file g) mark c i j,
  marked F mark /\ mark i=Some a /\ mark j=Some b /\
  checked_file (entry F c (arr (var i) (var j))).
Lemma linked_equal a b : linked a b -> a=b.
Proof. intros (g & F & m & c & i & j & H & I & J & C).
  eapply stock_port_rigid; [apply marked_flexible; [exact H|exact (proj1 C)]|exact I|exact J|exact C]. Qed.
Lemma linked_list xs ys : Forall2 linked xs ys -> xs=ys.
Proof. induction 1; [reflexivity|]. f_equal; auto using linked_equal. Qed.
Theorem checked_instance {X} (den:nat->X) args find alg r vs ps b :
  (forall f xs v, find f xs=Some v -> den v=alg f (map den xs)) ->
  lookup_walk args find nil (program r)=Some vs ->
  Forall2 linked ps (map (fun i=>nth i vs (args 0)) (premises r)) ->
  linked (nth (conclusion r) vs (args 0)) b ->
  (map den ps,den b)=instance (fun i=>den (args i)) alg r.
Proof.
  intros D Run P B. apply linked_list in P. apply linked_equal in B. subst ps b.
  unfold instance. pose proof (lookup_sound _ _ _ _ D _ _ _ Run) as E. cbn in E. rewrite <-E.
  rewrite map_map. f_equal; [apply map_ext; intro|]; apply read_map.
Qed.
Print Assumptions checked_instance.

(** Resolving an operation signature checks every earlier operand at its
    specified sort. There is no global inhabitance assumption on MM0 sorts. *)
Section Sorts.
Context {X:Type} (typed:X->nat->Prop) (args:nat->X) (alg:nat->list X->X)
  (signature:nat->list nat*nat) (formals:list nat).
Hypothesis params_typed : forall i s, nth_error formals i=Some s -> typed (args i) s.
Hypothesis operators_typed : forall f vs, Forall2 typed vs (fst (signature f)) ->
  typed (alg f vs) (snd (signature f)).
Inductive sorted_node (prior:list nat) : node -> nat -> Prop :=
| parameter_sorted i s : nth_error formals i=Some s -> sorted_node prior (param i) s
| operation_sorted f is : Forall2 (fun i s=>nth_error prior i=Some s) is (fst (signature f)) ->
    sorted_node prior (op f is) (snd (signature f)).
Lemma typed_slot vs ss i s : Forall2 typed vs ss -> nth_error ss i=Some s ->
  typed (nth i vs (args 0)) s.
Proof. intro H. revert i; induction H; intros []; cbn; try discriminate; auto.
  now intros [= <-]. Qed.
Lemma typed_build vs ss v s : Forall2 typed vs ss -> sorted_node ss v s ->
  typed (build args alg vs v) s.
Proof. intros T N. destruct N as [i s E|f is E]; cbn; [now apply params_typed|].
  apply operators_typed. induction E; cbn; constructor; eauto using typed_slot.
Qed.
Inductive sorted_graph : list nat -> list node -> list nat -> Prop :=
| sorted_end ss : sorted_graph ss nil ss
| sorted_next ss v s ns out : sorted_node ss v s -> sorted_graph (s::ss) ns out ->
    sorted_graph ss (v::ns) out.
Theorem typed_graph ss ns out : sorted_graph ss ns out ->
  forall vs, Forall2 typed vs ss -> Forall2 typed (walk args alg vs ns) out.
Proof. induction 1; cbn; eauto. intros vs V. apply IHsorted_graph.
  constructor; eauto using typed_build. Qed.
End Sorts.
Print Assumptions typed_graph.

(** Simultaneously interpreting actuals commutes with statement evaluation.
    A law is required only for an earlier declaration. Private calls acquire
    their laws by induction, including applications under open parameters. *)
Section Realization.
Context {X:Type} {n} (G:Ctx nat n) (holds:X->Term nat n)
  (alg:nat->list X->X) (has_sort:X->nat->Prop).
Definition admissible r (args:nat->X) :=
  forall i s, nth_error (formal_sorts r) i=Some s -> has_sort (args i) s.
Definition typed_values ps vs := Forall2 (fun p t=>G ⊢ t ⇐ holds p) ps vs.
Definition realizes (r:clause) (law:(nat->X)->list (Term nat n)->Term nat n) :=
  forall args ts, admissible r args -> let '(ps,b):=instance args alg r in
    typed_values ps ts -> G ⊢ law args ts ⇐ holds b.
Definition cell := (X*Term nat n)%type.
Definition valid (p:cell) := G ⊢ snd p ⇐ holds (fst p).
Inductive execution (available:list (clause*((nat->X)->list (Term nat n)->Term nat n)))
    (hs:list cell) : list cell -> Prop :=
| beginning : execution available hs nil
| hypothesis xs h : execution available hs xs -> In h hs -> execution available hs (h::xs)
| invoke xs i r law args operands advertised :
    execution available hs xs -> nth_error available i=Some (r,law) ->
    admissible r args -> Forall (fun p=>In p xs) operands ->
    (map fst operands,advertised)=instance args alg r ->
    execution available hs ((advertised,law args (map snd operands))::xs).

Lemma typed_operands (xs:list cell) : Forall valid xs -> typed_values (map fst xs) (map snd xs).
Proof. induction 1; cbn; now constructor. Qed.
Lemma execution_sound available hs xs :
  Forall (fun rl=>realizes (fst rl) (snd rl)) available ->
  Forall valid hs -> execution available hs xs -> Forall valid xs.
Proof.
  intros L H E. induction E as [|xs h E IH InH|xs i r law args ps b E IH At Sorted P Eq].
  - constructor.
  - constructor; [exact ((proj1 (Forall_forall _ _) H) h InH)|exact IH].
  - constructor; [|exact IH]. unfold valid; cbn.
    apply nth_error_In in At.
    pose proof ((proj1 (Forall_forall _ _) L) _ At) as R.
    change (realizes r law) in R. specialize (R args (map snd ps) Sorted).
    rewrite <-Eq in R. apply R, typed_operands.
    eapply Forall_impl; [|exact P]. intros p. exact ((proj1 (Forall_forall _ _) IH) p).
Qed.
Definition model_entry := (clause*((nat->X)->list (Term nat n)->Term nat n))%type.
Variable public_axioms : list model_entry.
Inductive library : list model_entry -> Prop :=
| start : library nil
| public_law xs rl : library xs -> In rl public_axioms -> library (rl::xs)
| private_body xs r body : library xs ->
    (forall args ts, admissible r args -> let '(ps,b):=instance args alg r in typed_values ps ts ->
       exists done_, execution xs (combine ps ts) ((b,body args ts)::done_)) ->
    library ((r,body)::xs).
Lemma zipped_inputs ps ts : typed_values ps ts -> Forall valid (combine ps ts).
Proof. induction 1; cbn; now constructor. Qed.
Theorem library_sound xs : Forall (fun rl=>realizes (fst rl) (snd rl)) public_axioms ->
  library xs -> Forall (fun rl=>realizes (fst rl) (snd rl)) xs.
Proof.
  intros A; induction 1 as [|xs rl L IH Hin|xs r body L IH E]; constructor; auto.
  - exact ((proj1 (Forall_forall _ _) A) rl Hin).
  - cbn. intros args ts Sorted. specialize (E args ts Sorted). destruct (instance args alg r) as [ps b].
    intro V. destruct (E V) as [done_ Run].
    pose proof (execution_sound _ _ _ IH (zipped_inputs _ _ V) Run) as All.
    now inversion All.
Qed.
End Realization.
Print Assumptions execution_sound.
Print Assumptions library_sound.
