From Stdlib Require Import List PeanoNat Bool Lia.
From PTSrk Require Import -(notations) Syntax Context Typing Ranks.
From PTSrk Require Import Reduction Congruence DefEq AbstractRewriting.
From PTSrk.MM0Compiler.Explicit Require Scoped ScopedAlpha Conversion ConversionReplay Mixed Symbolic.
Import ListNotations.

Record formula := Formula { sort_id:nat; syntax:Scoped.expr }.
Record parameter := Param { parameter_sort:nat; bound_name:option nat; dependencies:list nat }.
Record clause := Clause { parameters:list parameter; arena:nat->formula;
                         hypotheses:list nat; conclusion:nat }.
Definition deps c k := dependencies (nth k (parameters c) (Param 0 None [])).
Definition statement c := (parameters c,map (arena c) (hypotheses c),arena c (conclusion c)).
Record inst := Inst { rename_atom:nat->nat; operands:nat->Scoped.expr; frame:list nat }.
Definition image i f := Formula (sort_id f) (Scoped.instance (rename_atom i) (operands i) (syntax f)).
Definition within c i f := forall a, In a (Scoped.uses (deps c) (syntax f)) -> In a (frame i).
Record fresh c d i : Prop := Fresh {
  injective : forall a b, In a (frame i) -> In b (frame i) -> rename_atom i a=rename_atom i b -> a=b;
  declared : forall k a, In a (deps d k) -> In a (frame i);
  disjoint : forall k a, In a (frame i) -> In (rename_atom i a) (Scoped.uses (deps c) (operands i k)) -> In a (deps d k)
}.
Definition same_formula ds a b := sort_id a=sort_id b /\ ScopedAlpha.equivalent ds (syntax a) (syntax b)=true.
Definition template c d i a f := same_formula (deps c) (arena c a) (image i f) /\ within d i f.
Lemma literal_template c d i a f : arena c a=image i f -> within d i f -> template c d i a f.
Proof. intros E U;unfold template,same_formula;rewrite E;repeat split;auto;apply ScopedAlpha.reflex. Qed.
Inductive origin := axiom_name (name:nat) | derived (trace:Mixed.witness).
Record law := Law { claim:clause; provenance:origin }.
(** Bound actuals identify atoms; regular actuals supply the indicated
    arena expression. The proof may choose distinct actuals at two calls. *)
Definition arguments c d inst args := length args=length (parameters d) /\
  forall k j par, nth_error args k=Some j -> nth_error (parameters d) k=Some par ->
    sort_id (arena c j)=parameter_sort par /\ match bound_name par with
    | Some a=>syntax (arena c j)=Scoped.atom (rename_atom inst a)
    | None=>operands inst k=syntax (arena c j) end.
(** A library grows at its head in the induction. An MMB operand numbers
    earlier laws from zero in declaration order. *)
Definition lookup (ls:list law) i:=nth_error (rev ls) i.
Definition before (ls:list law) i:=skipn (length ls-i) ls.
Definition site := clause->clause->list nat->option inst.
Record semantics (library:list law) c (O:Mixed.operations) (at_call:site) : Prop := Semantics {
  application i args hs goal : Mixed.application O i args hs goal ->
    exists l ins, lookup library i=Some l /\ at_call c (claim l) args=Some ins /\ arguments c (claim l) ins args /\ fresh c (claim l) ins /\
      Forall2 (template c (claim l) ins) hs (map (arena (claim l)) (hypotheses (claim l))) /\
      template c (claim l) ins goal (arena (claim l) (conclusion (claim l)));
  sorting a b : Mixed.same_sort O a b -> sort_id (arena c a)=sort_id (arena c b);
  parts a b ps : Mixed.children O a b=Some ps -> ConversionReplay.operand_views (deps c) (fun j=>syntax (arena c j)) a b ps;
  expansion a m : Mixed.matches O a m=true -> ConversionReplay.opened (deps c) (fun j=>syntax (arena c j)) a m
}.

Section Model.
Variable n:nat.
Variable G:Ctx nat n.
Variables carrier primitive provable:nat->Term nat n.
Record world := World { families:nat->Scoped.family n; atoms:Scoped.env n }.
Definition val c w f := Scoped.read n carrier primitive (deps c) (families w) (syntax f) (fun i=>var i) (atoms w).
Definition assertion c w f := app (provable (sort_id f)) (val c w f).
Definition classifier c w j := assertion c w (arena c j).
Definition rebase c d i w := World
  (Scoped.actual n carrier primitive (deps c) (deps d) (families w) (operands i) (rename_atom i) (atoms w))
  (fun a=>atoms w (rename_atom i a)).
Lemma specialization c d i w a f : fresh c d i -> template c d i a f ->
  classifier c w a=assertion d (rebase c d i w) f.
Proof.
  intros [inj dec apart] [[S A] U]. unfold classifier,assertion,val; rewrite S.
  rewrite (ScopedAlpha.read_alpha _ _ _ A n carrier primitive (families w) n (fun i=>var i) (atoms w)).
  cbn [image sort_id syntax rebase atoms families]. f_equal.
  apply (Scoped.instantiate_scoped n carrier primitive (deps c) (deps d) (families w)
    (operands i) (rename_atom i) (frame i) (atoms w) inj dec apart _ U).
  split; intros; [reflexivity|symmetry;apply replace_var].
Qed.

(** A model has typed carriers, formula families and admissible substitutions.
    Its only proof constants below are realizers of public axioms. *)
Variable admissible:clause->world->Prop.
Variable at_call:site.
Hypotheses (formation:forall c w j, admissible c w -> exists r,@typ nat RankSorts n G (classifier c w j) (𝓤 r))
  (substitution:forall c d i args w, admissible c w -> at_call c d args=Some i -> arguments c d i args -> fresh c d i ->
    Forall (within d i) (map (arena d) (conclusion d::hypotheses d)) -> admissible d (rebase c d i w)).
Variable public_axiom:nat->world->list (Term nat n)->Term nat n.
Definition typed (T t:Term nat n) := @typ nat RankSorts n G t T.
Definition inputs c w hs := Forall2 typed (map (classifier c w) (hypotheses c)) hs.

(** The denotation records the source's particular axiom, actuals and
    ordered proof operands. Private theorems use their earlier library. *)
Inductive denotes : list law->clause->world->list (Term nat n)->Mixed.witness->Term nat n->Prop :=
| hyp_ref ls c w hs j t : nth_error hs j=Some t -> denotes ls c w hs (Mixed.premise j) t
| use_axiom ls c w hs i args ps ts d k ins :
    lookup ls i=Some (Law d (axiom_name k)) -> at_call c d args=Some ins ->
    Forall2 (denotes ls c w hs) ps ts ->
    denotes ls c w hs (Mixed.apply_rule i args ps) (public_axiom k (rebase c d ins w) ts)
| use_derived ls c w hs i args ps ts d p ins t :
    lookup ls i=Some (Law d (derived p)) -> at_call c d args=Some ins ->
    Forall2 (denotes ls c w hs) ps ts ->
    denotes (before ls i) d (rebase c d ins w) ts p t ->
    denotes ls c w hs (Mixed.apply_rule i args ps) t.

Definition realizes ls l := forall w ts, admissible (claim l) w -> inputs (claim l) w ts ->
  exists t, typed (classifier (claim l) w (conclusion (claim l))) t /\
    match provenance l with axiom_name name=>t=public_axiom name w ts
                          | derived p=>denotes ls (claim l) w ts p t end.
Fixpoint library_model ls := match ls with []=>True | l::tl=>realizes tl l /\ library_model tl end.
Lemma earlier ls i l : library_model ls -> lookup ls i=Some l -> realizes (before ls i) l.
Proof.
  unfold lookup,before;revert i;induction ls as [|x ls IH];intros i M E;[destruct i;discriminate|].
  destruct M as [X L];cbn [rev] in E. destruct (Nat.lt_ge_cases i (length ls)) as [I|I].
  - rewrite nth_error_app1 in E by (rewrite length_rev;lia).
    cbn [length];rewrite Nat.sub_succ_l by lia;cbn [skipn];now apply IH.
  - assert (B:i<length (rev ls++[x])) by (apply nth_error_Some;congruence).
    rewrite length_app,length_rev in B;cbn [length] in B;assert (i=length ls) by lia;subst i.
    rewrite nth_error_app2,length_rev,Nat.sub_diag in E by (rewrite length_rev;lia).
    injection E as <-; unfold before;cbn [length];replace (S (length ls)-length ls) with 1 by lia;exact X.
Qed.
Lemma lookup2 {A B} (R:A->B->Prop) xs ys i a : Forall2 R xs ys -> nth_error xs i=Some a ->
  exists b,nth_error ys i=Some b /\ R a b.
Proof. intro F; revert i; induction F; intros [|i] E; cbn in *; try discriminate; [injection E as <-; eauto|eauto]. Qed.
Lemma sequence2 {A B C} (R:A->C->Prop) (S:B->C->Prop) xs ys :
  Forall2 (fun x y=>exists z,R x z /\ S y z) xs ys -> exists zs, Forall2 R xs zs /\ Forall2 S ys zs.
Proof. induction 1; [exists [];auto|]. destruct H as [z []],IHForall2 as [zs []];exists (z::zs); auto. Qed.

Lemma typed_instances c d ins w xs fs ts : fresh c d ins -> Forall2 (template c d ins) xs fs ->
  Forall2 (fun j=>typed (classifier c w j)) xs ts ->
  Forall2 typed (map (assertion d (rebase c d ins w)) fs) ts.
Proof.
  intros F H; revert ts; induction H; intros ts T; inversion T; subst; cbn; constructor; auto.
  rewrite <-(specialization _ _ _ w _ _ F H); assumption.
Qed.
Theorem mixed_realizes ls c O initial cs heap a p :
  semantics ls c O at_call -> library_model ls ->
  Mixed.run O (hypotheses c) Symbolic.linked ([],map Mixed.expr initial,0) cs
    ([Mixed.proof a p],heap,length (hypotheses c)) -> Symbolic.linked a (conclusion c) ->
  realizes ls (Law c (derived p)).
Proof.
  intros [calls sorts congr expands] prior R L. apply Symbolic.linked_equal in L; subst a.
  intros w hs W Hs; cbn [claim provenance] in *.
  set (V:=fun a p=>exists t, typed (classifier c w a) t /\ denotes ls c w hs p t).
  set (E:=ConversionReplay.eqn_at n carrier primitive (deps c) (families w) (fun j=>syntax (arena c j))).
  assert (safe:Mixed.safe E V ([Mixed.proof (conclusion c) p],heap,length (hypotheses c))).
  { eapply (Mixed.run_preserves O (hypotheses c) E V).
    - intros j m s rho; reflexivity.
    - intros a b H m s rho; symmetry; apply H.
    - intros a b d AB BD m s rho; transitivity (Scoped.read n carrier primitive (deps c) (families w) (syntax (arena c b)) s rho); [apply AB|apply BD].
    - intros; eapply ConversionReplay.operand_step; eauto.
    - intros; apply ConversionReplay.opened_step,expands; auto.
    - intros a b t S AB [u [T D]]. exists u; split; auto. destruct (formation _ _ a W) as [r U].
      eapply (Conversion.transport G u (classifier c w b) _ r); [|exact U|exact T].
      unfold classifier,assertion; rewrite (sorts _ _ S); apply app_cong_r; symmetry; apply AB.
    - intros j e I. unfold inputs in Hs. assert (K:nth_error (map (classifier c w) (hypotheses c)) j=Some (classifier c w e)) by (rewrite nth_error_map,I;reflexivity).
      destruct (lookup2 _ _ _ _ _ Hs K) as [t [It T]]. exists t; split; auto; now constructor.
    - intros i args expected b ps S H. destruct (calls _ _ _ _ S) as (l & ins & I & A & actuals & F & prem & goal).
      destruct (sequence2 _ _ _ _ H) as (ts & T & D).
      assert (inputs' : inputs (claim l) (rebase c (claim l) ins w) ts).
      { unfold inputs,classifier at 1. rewrite <-map_map. eapply typed_instances; eassumption. }
      assert (adm:admissible (claim l) (rebase c (claim l) ins w)).
      { eapply substitution; eauto. cbn; constructor; [exact (proj2 goal)|].
        clear -prem. induction prem;constructor; [exact (proj2 H)|exact IHprem]. }
      destruct (earlier _ _ _ prior I _ _ adm inputs') as [t [Tt Dt]].
      exists t; split; [rewrite (specialization _ _ _ w _ _ F goal);exact Tt|].
      destruct l as [d [k|q]]; cbn in *; [subst t; eapply use_axiom|eapply use_derived]; eauto.
    - eapply Mixed.run_change; [exact R|exact Symbolic.linked_equal].
    - split; [exact I|]. apply Forall_forall; intros x Hx;apply in_map_iff in Hx as [? [<- _]]; exact I. }
  exact (proj1 (proj1 safe)).
Qed.
Definition surface := (list parameter*list formula*formula)%type.
Definition surface_dec (a b:surface) : {a=b}+{a<>b}.
Proof. repeat decide equality. Defined.
Definition public := (nat*bool*surface)%type.
Variable spec:list public.
Definition agrees k name is_axiom c := match nth_error spec k with
  | Some (nm,flag,claim)=>Nat.eqb nm name && Bool.eqb flag is_axiom &&
                          (if surface_dec (statement c) claim then true else false)
  | None=>false end.
Lemma agreement k name ax c : agrees k name ax c=true -> nth_error spec k=Some (name,ax,statement c).
Proof. unfold agrees. destruct (nth_error spec k) as [[[nm b] f]|] eqn:T; try discriminate.
  intro H; apply andb_true_iff in H as [H D]; apply andb_true_iff in H as [N B].
  apply Nat.eqb_eq in N. destruct (surface_dec (statement c) f); try discriminate. destruct b,ax; simpl in B; try discriminate; rewrite N, e; reflexivity. Qed.

(** A public row consumes exactly one entry of the independently supplied
    specification. A private row is available to later proofs at its own
    earlier-row index and never advances the public position. *)
Definition verified ls c p (L:nat->nat->Prop) := exists O initial cs heap a,
  semantics ls c O at_call /\ Mixed.run O (hypotheses c) L ([],map Mixed.expr initial,0) cs
    ([Mixed.proof a p],heap,length (hypotheses c)) /\ L a (conclusion c).
Inductive prefix (L:nat->nat->Prop) : nat->list law->Prop :=
| empty : prefix L 0 []
| accept_axiom k ls c name : prefix L k ls -> agrees k name true c=true ->
    prefix L (S k) (Law c (axiom_name name)::ls)
| private k ls c p : prefix L k ls -> verified ls c p L -> prefix L k (Law c (derived p)::ls)
| publish k ls c name p : prefix L k ls -> verified ls c p L -> agrees k name false c=true ->
    prefix L (S k) (Law c (derived p)::ls).
Lemma verified_change ls c p (L K:nat->nat->Prop) : verified ls c p L -> (forall a b,L a b -> K a b) -> verified ls c p K.
Proof. intros (O & init & cs & h & a & op & run & last) H.
  exists O,init,cs,h,a; split; auto; split; [eapply Mixed.run_change; eauto|auto]. Qed.
Lemma prefix_change (L K:nat->nat->Prop) k ls : prefix L k ls -> (forall a b,L a b -> K a b) -> prefix K k ls.
Proof. intros H F; induction H; [constructor|eapply accept_axiom|eapply private|eapply publish]; eauto using verified_change. Qed.
Hypothesis axioms : forall k c name, nth_error spec k=Some (name,true,statement c) ->
  forall w ts, admissible c w -> inputs c w ts -> typed (classifier c w (conclusion c)) (public_axiom name w ts).
Lemma verified_realizes ls c p : library_model ls -> verified ls c p Symbolic.linked -> realizes ls (Law c (derived p)).
Proof. intros M (O & init & cs & h & a & op & run & last); eapply mixed_realizes; eauto. Qed.
Lemma prefix_realizes k ls : prefix Symbolic.linked k ls -> library_model ls.
Proof.
  induction 1; cbn [library_model]; auto; split; auto using verified_realizes.
  intros w ts W P; exists (public_axiom name w ts); split; [apply (axioms k); auto using agreement|reflexivity].
Qed.
Theorem named_theorem k ls c name p :
  prefix Symbolic.linked k ls -> verified ls c p Symbolic.linked -> agrees k name false c=true ->
  nth_error spec k=Some (name,false,statement c) /\
  forall w ts, admissible c w -> inputs c w ts ->
    exists t, @typ nat RankSorts n G t (classifier c w (conclusion c)) /\ denotes ls c w ts p t.
Proof. intros H V A; split; [apply agreement,A|apply (verified_realizes _ _ _ (prefix_realizes _ _ H) V)]. Qed.
End Model.
Print Assumptions mixed_realizes.
Print Assumptions named_theorem.
