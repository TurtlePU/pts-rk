From Stdlib Require Import List PeanoNat.
From PTSrk Require Import -(notations) Syntax Context.
From PTSrk Require Import Reduction AbstractRewriting.
From PTSrk Require Import -(notations) Typing Preservation Ranks.
From PTSrk.MM0Compiler Require DependencyScope.
From PTSrk.MM0Compiler.Explicit Require GroundCalls ScopeMasks.
From PTSrk.MM0Compiler.Inhabitation Require Dummy.
Import ListNotations.

(** A retained operand is an application. Each selected atom position of a
    regular operand becomes one annotated lambda, in declaration order. *)
Inductive expr :=
| atom (key:nat) | formal (slot:nat) | symbol (op:nat)
| ap (f a:expr) | bind (sort key:nat) (body:expr).
Fixpoint uses (ds:nat->list nat) e := match e with
| atom a=>[a] | formal k=>ds k | symbol _=>[]
| ap f a=>uses ds f++uses ds a | bind _ a body=>a::uses ds body end.
Fixpoint instance (ren:nat->nat) (args:nat->expr) e := match e with
| atom a=>atom (ren a) | formal k=>args k | symbol h=>symbol h
| ap f a=>ap (instance ren args f) (instance ren args a)
| bind s a t=>bind s (ren a) (instance ren args t) end.

Definition env n := nat->Term nat n.
Definition sub b n := Fin b->Term nat n.
Definition family b := forall n, sub b n -> list (Term nat n) -> Term nat n.
Definition put {X} (r:nat->X) a v i := if Nat.eq_dec i a then v else r i.
Fixpoint assign {X} (ks:list nat) (xs:list X) (r:nat->X) := match ks,xs with
| k::tl,x::vs=>assign tl vs (put r k x) | _,_=>r end.
Lemma assign_map {X Y} (f:X->Y) ks : forall xs (r:nat->X) (q:nat->Y) i,
  f (r i)=q i -> f (assign ks xs r i)=assign ks (map f xs) q i.
Proof.
  induction ks as [|k ks IH]; destruct xs; cbn; auto.
  intros r q i H. apply IH. unfold put; destruct (Nat.eq_dec i k); auto.
Qed.
Lemma assign_agree {X} ks xs (r q:nat->X) i : r i=q i -> assign ks xs r i=assign ks xs q i.
Proof.
  revert xs r q; induction ks as [|k ks IH]; destruct xs; cbn; auto.
  intros r q H; apply IH. unfold put; destruct (Nat.eq_dec i k); auto.
Qed.
Definition lift {b n} (s:sub b n) : sub b (S n) := fun i=>shift (s i).
Definition enter {n} a (r:env n) : env (S n) := put (fun i=>shift (r i)) a (var fzero).
Definition comp {a b c} (s:sub a b) (t:sub b c) : sub a c := fun i=>replace t (s i).

Section Read.
Variable b:nat.
Variables car op:nat->Term nat b.
Fixpoint read (ds:nat->list nat) (F:nat->family b) e {n} (s:sub b n) (r:env n) :=
  match e with
  | atom a=>r a | formal k=>F k n s (map r (ds k))
  | symbol h=>replace s (op h)
  | ap f a=>app (read ds F f s r) (read ds F a s r)
  | bind z a t=>lam (replace s (car z)) (read ds F t (lift s) (enter a r))
  end.
Lemma map_agree {X Y} (f g:X->Y) xs : (forall x, In x xs -> f x=g x) -> map f xs=map g xs.
Proof. apply map_ext_in. Qed.
Theorem read_support ds F e n (s:sub b n) r q :
  (forall a, In a (uses ds e) -> r a=q a) -> read ds F e s r=read ds F e s q.
Proof.
  revert n s r q; induction e; cbn; intros n s r q H; auto.
  - f_equal; now apply map_agree.
  - f_equal; [apply IHe1|apply IHe2]; intros; apply H,in_or_app; auto.
  - f_equal; apply IHe. intros i I. unfold enter,put.
    destruct (Nat.eq_dec i key); [reflexivity|f_equal; apply H; now right].
Qed.

Definition natural (F:nat->family b) := forall k n m (s:sub b n) (t:sub n m) xs,
  replace t (F k n s xs)=F k m (comp s t) (map (replace t) xs).
Lemma read_env ds F e : (forall k n (s t:sub b n) xs,
    (forall i,s i=t i)-> F k n s xs=F k n t xs) ->
  forall n (s t:sub b n) r q, (forall i,s i=t i) -> (forall i,r i=q i) ->
    read ds F e s r=read ds F e t q.
Proof.
  intro E; induction e; cbn; intros n s t r q H G; auto.
  - replace (map r (ds slot)) with (map q (ds slot)) by (apply map_agree; auto). now apply E.
  - now apply replace_ext.
  - f_equal; auto.
  - f_equal; [now apply replace_ext|]. apply IHe.
    + intro i; unfold lift; now rewrite H.
    + intro i; unfold enter,put; destruct (Nat.eq_dec i key); [reflexivity|now rewrite G].
Qed.
Theorem read_substitution ds F (N:natural F) (E:forall k n (s t:sub b n) xs,
  (forall i,s i=t i)->F k n s xs=F k n t xs) e :
  forall n m (s:sub b n) (t:sub n m) r,
  replace t (read ds F e s r)=read ds F e (comp s t) (fun i=>replace t (r i)).
Proof.
  induction e; cbn; intros; auto.
  - rewrite N,map_map; reflexivity.
  - apply replace_replace.
  - f_equal; auto.
  - f_equal; [apply replace_replace|]. rewrite IHe. apply read_env; [exact E| |].
    + intro i; apply DependencyScope.replace_shift.
    + intro i; unfold enter,put; destruct (Nat.eq_dec i key); [reflexivity|apply DependencyScope.replace_shift].
Qed.

(** A regular formal of the public interpretation is an ordinary PTS term
    applied to its selected atom values. It obeys the two environment laws. *)
Definition public_family (f:nat->Term nat b) k : family b := fun n s xs=>
  fold_left (@app nat n) xs (replace s (f k)).
Lemma replace_apps n m (t:sub n m) xs f :
  replace t (fold_left (@app nat n) xs f)=fold_left (@app nat m) (map (replace t) xs) (replace t f).
Proof. revert f; induction xs; cbn; intros; auto. Qed.
Lemma public_natural f : natural (public_family f).
Proof. intros k n m s t xs. unfold public_family. now rewrite replace_apps,replace_replace. Qed.
Lemma public_ext f k n (s t:sub b n) xs : (forall i,s i=t i) ->
  public_family f k n s xs=public_family f k n t xs.
Proof. unfold public_family; intro E; f_equal; now apply replace_ext. Qed.

(** Reading a closed operand and applying it to its selected atoms performs
    real beta steps of the original annotated PTS, one per selected position. *)
Definition telescope (ks:list (nat*nat)) e := fold_right (fun k t=>bind (fst k) (snd k) t) e ks.
Lemma telescope_uses ds keys e : uses ds (telescope keys e)=map snd keys++uses ds e.
Proof. induction keys as [|[z a] ks IH]; [reflexivity|].
  change (a::uses ds (telescope ks e)=a::(map snd ks++uses ds e)). now rewrite IH. Qed.
Section Beta.
Variables (ds:nat->list nat) (F:nat->family b).
Hypotheses (N:natural F) (E:forall k n (s t:sub b n) xs,
    (forall i,s i=t i)-> F k n s xs=F k n t xs).
Lemma open_one z a e n (s:sub b n) r u :
  app (read ds F (bind z a e) s r) u →ᵝ read ds F e s (put r a u).
Proof.
  cbn [read]. replace (read ds F e s (put r a u)) with
    (subst (read ds F e (lift s) (enter a r)) u); [apply step_beta|].
  unfold subst. rewrite (read_substitution ds F N E). apply read_env; [exact E| |].
  - intro i; exact (DependencyScope.erase_excluded 0 (s i) u).
  - intro i; unfold enter,put; destruct (Nat.eq_dec i a); [reflexivity|].
    exact (DependencyScope.erase_excluded 0 (r i) u).
Qed.
Theorem close_open ks e n (s:sub b n) r xs : length ks=length xs ->
  fold_left (@app nat n) xs (read ds F (telescope ks e) s r) ↠ᵝ
  read ds F e s (assign (map snd ks) xs r).
Proof.
  assert (lift_apps:forall (us:list (Term nat n)) g h, g ↠ᵝ h ->
    fold_left (@app nat n) us g ↠ᵝ fold_left (@app nat n) us h).
  { induction us; cbn; intros; auto; apply IHus; now apply GroundCalls.reduce_fn. }
  revert xs r. induction ks as [|[z a] ks IH]; intros [|x xs] r L; try discriminate; [reflexivity|].
  cbn [fold_left map snd assign]. transitivity
    (fold_left (@app nat n) xs (read ds F (telescope ks e) s (put r a x))).
  - apply lift_apps,rtc_in,open_one.
  - apply IH; now injection L.
Qed.
Theorem typed_close_open ks e n (s:sub b n) r xs (G:Ctx nat n) T :
  length ks=length xs -> @wf nat RankSorts n G ->
  @typ nat RankSorts n G (fold_left (@app nat n) xs (read ds F (telescope ks e) s r)) T ->
  @typ nat RankSorts n G (read ds F e s (assign (map snd ks) xs r)) T.
Proof.
  intros L W. pose proof (close_open ks e n s r xs L) as R.
  induction R as [x|x y z S R IH]; intro T0; [exact T0|apply IH; eapply subject_reduction; eassumption].
Qed.
End Beta.

(** Capture-free application of an entire private or public statement. Identities
    need be injective only on this callee's finite atom frame. *)
Section Call.
Variables (caller callee:nat->list nat) (F:nat->family b) (A:nat->expr)
          (ren:nat->nat) (frame:list nat) (base:env b).
Hypothesis injective : forall i j, In i frame -> In j frame -> ren i=ren j -> i=j.
Hypothesis declared : forall k i, In i (callee k) -> In i frame.
Hypothesis fresh : forall k i, In i frame -> In (ren i) (uses caller (A k)) -> In i (callee k).
Definition actual k : family b := fun n s xs=>read caller F (A k) s
  (assign (map ren (callee k)) xs (fun a=>replace s (base a))).
Lemma actual_ext (E:forall k n (s t:sub b n) xs,
    (forall i,s i=t i)-> F k n s xs=F k n t xs) k n (s t:sub b n) xs :
    (forall i,s i=t i) -> actual k n s xs=actual k n t xs.
Proof.
  intro H. unfold actual. apply read_env; auto.
  intro i; apply assign_agree; now apply replace_ext.
Qed.
Theorem actual_natural (N:natural F) (E:forall k n (s t:sub b n) xs,
    (forall i,s i=t i)-> F k n s xs=F k n t xs) : natural actual.
Proof.
  intros k n m s t xs; unfold actual. rewrite (read_substitution caller F N E).
  apply read_env; auto. intro i. apply assign_map, replace_replace.
Qed.
Definition related {n} (s:sub b n) (r q:env n) :=
  (forall i, In i frame -> r i=q (ren i)) /\
  (forall a, ~In a (map ren frame) -> q a=replace s (base a)).
Lemma assign_out {X} ks xs (q:nat->X) a : ~In a ks -> assign ks xs q a=q a.
Proof.
  revert xs q; induction ks as [|i ks IH]; destruct xs; cbn; auto.
  intros q H; rewrite IH by intuition. unfold put; destruct (Nat.eq_dec a i) as [->|_].
  - exfalso; apply H; now left.
  - reflexivity.
Qed.
Lemma assign_hit {X} (v:nat->X) ks q j :
  (forall i,In i ks -> In i frame) -> In j ks ->
  assign (map ren ks) (map v ks) q (ren j)=v j.
Proof.
  revert q; induction ks as [|i ks IH]; cbn; intros q D J; [contradiction|].
  destruct (in_dec Nat.eq_dec j ks) as [K|K].
  - apply IH; auto.
  - destruct J as [<-|J]; [|contradiction].
    assert (out:~In (ren i) (map ren ks)).
    { intros M; apply in_map_iff in M as [u [R U]]. apply K.
      assert (u=i) by (apply injective; auto); now subst. }
    rewrite assign_out by exact out. unfold put; destruct (Nat.eq_dec (ren i) (ren i)); congruence.
Qed.
Lemma related_enter n (s:sub b n) r q i : In i frame -> related s r q ->
  related (lift s) (enter i r) (enter (ren i) q).
Proof.
  intros I [R Q]; split.
  - intros j J; unfold enter,put. destruct (Nat.eq_dec j i) as [->|D]; destruct (Nat.eq_dec _ _) as [X|Y];
      try congruence; [exfalso; apply D; now apply injective|now rewrite R].
  - intros a H. unfold enter,put. destruct (Nat.eq_dec a (ren i)) as [->|_].
    + exfalso; apply H; now apply in_map.
    + rewrite Q by exact H. unfold lift,shift. now rewrite rename_replace.
Qed.
Theorem instantiate_scoped e :
  (forall i, In i (uses callee e) -> In i frame) ->
  forall n (s:sub b n) r q, related s r q ->
    read caller F (instance ren A e) s q = read callee actual e s r.
Proof.
  induction e; cbn; intros D n s r q R.
  - symmetry; apply R,D; now left.
  - unfold actual; apply read_support. intros a U.
    destruct (in_dec Nat.eq_dec a (map ren frame)) as [J|J].
    + apply in_map_iff in J as [j [<- I]]. rewrite assign_hit; [symmetry; now apply R|apply declared|now apply fresh].
    + rewrite assign_out; [now apply R|]. intros M; apply J. apply in_map_iff in M as [i [<- I]].
      apply in_map; now apply (declared slot).
  - reflexivity.
  - f_equal; [apply IHe1|apply IHe2]; auto; intros; apply D,in_or_app; auto.
  - f_equal; apply IHe; [intros; apply D; now right|apply related_enter; auto; apply D; now left].
Qed.
End Call.
(** A successful binary-mask check supplies both premises of capture-free
    instantiation. [encoded] relates the bits in a regular operand to the
    names in the expression. Unused slots of the total maps may be empty. *)
Lemma unique_image (ps:list (nat*nat)) i j a : NoDup (map snd ps) ->
  In (i,a) ps -> In (j,a) ps -> i=j.
Proof.
  induction ps as [|[k v] ps IH]; cbn; intros ND I J; [contradiction|].
  inversion ND as [|? ? N D]; subst. destruct I as [I|I], J as [J|J]; [congruence| | |eauto].
  - injection I as <- <-. exfalso; apply N; exact (in_map snd _ _ J).
  - injection J as <- <-. exfalso; apply N; exact (in_map snd _ _ I).
Qed.
Theorem checked_instance caller callee F A ren frame (base:env b) operands state
  (ok:ScopeMasks.check ScopeMasks.empty operands=Some state)
  (images:forall i, In i frame -> In (i,ren i) (ScopeMasks.images state))
  (declared:forall k i, In i (callee k) -> In i frame)
  (encoded:forall k, uses caller (A k)=[] \/ exists mask vars,
    In (mask,vars) (ScopeMasks.actuals state) /\
    (forall a, In a (uses caller (A k)) -> ScopeMasks.bit vars a=true) /\
    (forall i, ScopeMasks.bit mask i=true -> In i (callee k))) e :
  (forall i, In i (uses callee e) -> In i frame) ->
  forall n (s:sub b n) r q, related ren frame base s r q ->
    read caller F (instance ren A e) s q =
    read callee (actual caller callee F A ren base) e s r.
Proof.
  destruct (ScopeMasks.call_fresh _ _ ok) as [D M].
  apply instantiate_scoped; [|exact declared|].
  - intros i j I J Q; apply (unique_image _ _ _ (ren j) D); [rewrite <-Q|]; now apply images.
  - intros k i I U; destruct (encoded k) as [empty|[m [v [V [InV InM]]]]].
    + rewrite empty in U; contradiction.
    + apply InM; eapply M; [now apply images|exact V|now apply InV].
Qed.
End Read.

(** Substituting for any outer variable commutes with weakening across k
    annotated binders. A dummy's carrier must be inhabited by the caller. *)
Definition scoped_weaken := @DependencyScope.under_weaken.
Definition dummy_from_interpretation := Dummy.witness_typed.
Definition empty_carrier_obstruction := Dummy.K_empty.
Print Assumptions public_natural.
Print Assumptions typed_close_open.
Print Assumptions actual_natural.
Print Assumptions checked_instance.
Print Assumptions close_open.
Print Assumptions read_support.
Print Assumptions read_substitution.
Print Assumptions instantiate_scoped.
Print Assumptions scoped_weaken.
Print Assumptions dummy_from_interpretation.
Print Assumptions empty_carrier_obstruction.
