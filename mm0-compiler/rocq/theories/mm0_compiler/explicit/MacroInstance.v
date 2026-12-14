From Stdlib Require Import List PeanoNat Compare_dec Bool Lia.
From PTSrk.MM0Compiler.Explicit Require Scoped ScopedAlpha Conversion ReleaseMeaning.
Import ListNotations.
Import ScopedAlpha.

(** Inside an existing lexical scope, an outer binder affects only an atom
    that was free there. This includes implicit arguments of a formal. *)
Definition extend_name depth outer x:=match x with bound j=>bound j | free a=>
 match locate outer a with bound j=>bound (depth+j)|free b=>free b end end.
Lemma append_name inner outer a : locate (inner++outer) a =
 extend_name (length inner) outer (locate inner a).
Proof. induction inner as [|i ks IH];cbn [length List.app locate];[unfold extend_name;destruct (locate outer a);reflexivity|].
 destruct (Nat.eqb_spec a i);[reflexivity|];rewrite IH;destruct (locate ks a) as [j|b];cbn [extend_name under];
 try reflexivity;destruct (locate outer b);reflexivity. Qed.
Lemma free_key ctx a b : locate ctx a=free b -> a=b.
Proof. induction ctx as [|i ctx IH];cbn [locate];[congruence|].
 destruct (a=?i);[discriminate|];destruct (locate ctx a) as [j|v];cbn;intros E;[discriminate|now apply IH]. Qed.
Lemma lift_key l r p q a b : length l=length r -> locate l a=locate r b ->
 locate p a=locate q a -> locate (l++p) a=locate (r++q) b.
Proof. intros L E F;rewrite !append_name,L,<-E;destruct (locate l a) as [j|v] eqn:K;
 [reflexivity|]. pose proof (free_key l a v K) as V. subst v;cbn [extend_name];now rewrite F. Qed.
Lemma external_scope ds x : forall y l r p q,length l=length r->compare ds l r x y=true ->
 (forall a,In a (Scoped.uses ds x)->locate p a=locate q a) ->
 compare ds (l++p) (r++q) x y=true.
Proof. induction x;intros y l r p q L E F;destruct y;cbn [compare] in *;try discriminate.
 - apply same_name,lift_key;auto;[now apply same_name|apply F;now left].
 - apply andb_true_iff in E as [I E];apply andb_true_iff;split;auto.
   apply forallb_forall;intros a A;apply same_name,lift_key;[exact L| |exact (F a A)].
   apply same_name,(proj1 (forallb_forall _ _) E),A.
 - exact E.
 - apply andb_true_iff in E as [A B];apply andb_true_iff;split;
   [eapply IHx1|eapply IHx2];eauto;intros;apply F,in_or_app;auto.
 - apply andb_true_iff in E as [A E];apply andb_true_iff;split;auto.
   change (compare ds ((key::l)++p) ((key0::r)++q) x y=true).
   eapply IHx;[cbn;lia|exact E|];intros;apply F;now right. Qed.

(** Choosing fresh images independently at two uses of a nested definition
    gives the same scope comparison. Non-private bound formals may alias. *)
Section Application.
Variables (ds:nat->list nat) (private:nat->bool) (known:nat->Prop)
 (l r:nat->nat) (xs ys:nat->Scoped.expr).
Hypotheses (keys:forall i j,known i->known j->(l i=l j <-> r i=r j))
 (fixed:forall i,known i->private i=false->l i=r i)
 (away:forall i k a,known i->private i=true->In a (Scoped.uses ds (xs k))->l i<>a /\ r i<>a)
 (args:forall k,equivalent ds (xs k) (ys k)=true).
Lemma named ctx i : Forall known ctx->known i->(In i ctx \/ private i=false)->
 locate (map l ctx) (l i)=locate (map r ctx) (r i).
Proof. intros C K;induction C as [|j rest J C IH];cbn [map locate];intros E.
 - destruct E as [[]|P];now rewrite fixed.
 - destruct (Nat.eqb_spec (l i) (l j)) as [L|L],(Nat.eqb_spec (r i) (r j)) as [R|R];
   try (exfalso;apply R,(proj1 (keys i j K J)),L);try (exfalso;apply L,(proj2 (keys i j K J)),R);
   [reflexivity|f_equal;apply IH;destruct E as [[Q|Q]|Q];intuition congruence]. Qed.
Lemma untouched ctx k a : Forall known ctx->In a (Scoped.uses ds (xs k))->
 locate (map l ctx) a=locate (map r ctx) a.
Proof. intros C I;induction C as [|j ctx K C IH];cbn [map locate];[reflexivity|].
 destruct (private j) eqn:P.
 - destruct (away _ _ _ K P I) as [L R];destruct (Nat.eqb_spec a (l j)),(Nat.eqb_spec a (r j));congruence.
 - rewrite (fixed _ K P),IH;reflexivity. Qed.
Lemma under_template body : forall ctx,Forall known ctx ->
 (forall i,In i (Conversion.names body)->known i) ->
 (forall i,Conversion.free (fun _=>[]) body i->In i ctx \/ private i=false) ->
 compare ds (map l ctx) (map r ctx) (Scoped.instance l xs body) (Scoped.instance r ys body)=true.
Proof. induction body;intros ctx C K N;cbn [Scoped.instance compare].
 - apply same_name,named;auto;[apply K;now left|apply N;reflexivity].
 - exact (external_scope ds (xs slot) (ys slot) [] [] _ _ eq_refl (args slot) (fun a=>untouched ctx slot a C)).
 - apply Nat.eqb_refl.
 - apply andb_true_iff;split;[eapply IHbody1|eapply IHbody2];auto;intros i I;
   first [apply K,in_or_app;auto|apply N;cbn;auto].
 - rewrite Nat.eqb_refl;cbn [andb].
   change (compare ds (map l (key::ctx)) (map r (key::ctx)) (Scoped.instance l xs body) (Scoped.instance r ys body)=true).
   apply IHbody;[constructor;[apply K;now left|exact C]|intros i I;apply K;now right|].
   intros i I;destruct (Nat.eq_dec key i) as [->|D];[left;now left|].
   destruct (N i (conj D I));[left;now right|now right]. Qed.
Theorem apply_template body :
 (forall i,In i (Conversion.names body)->known i) ->
 (forall i,Conversion.free (fun _=>[]) body i->private i=false) ->
 equivalent ds (Scoped.instance l xs body) (Scoped.instance r ys body)=true.
Proof. intros K F;exact (under_template body [] (Forall_nil _) K (fun i I=>or_intror (F i I))). Qed.
End Application.

(** Composition of the substitutions used when a theorem calls a definition
    whose body has already opened earlier definitions. *)
Lemma compose outer actuals inner children body :
 Scoped.instance outer actuals (Scoped.instance inner children body)=
 Scoped.instance (fun i=>outer(inner i)) (fun k=>Scoped.instance outer actuals (children k)) body.
Proof. induction body;cbn [Scoped.instance];congruence. Qed.
Print Assumptions apply_template.
Print Assumptions compose.

Definition maximum:=fold_right Nat.max 0.
Lemma member_bound i xs : In i xs->i<=maximum xs.
Proof. induction xs as [|x xs IH];cbn;[contradiction|];intros [->|I];[apply Nat.le_max_l|].
 eapply Nat.le_trans;[exact (IH I)|apply Nat.le_max_r]. Qed.
Definition fallback (xs:list Scoped.expr) k:=nth k xs (Scoped.symbol 0).
Definition pool ds pub xs:=S (maximum (pub++flat_map (Scoped.uses ds) xs)).
Lemma public_bound ds pub xs i : In i pub->i<pool ds pub xs.
Proof. intro I;apply le_n_S,member_bound,in_or_app;auto. Qed.
Lemma argument_bound ds pub xs k i : In i (Scoped.uses ds (fallback xs k))->i<pool ds pub xs.
Proof. unfold fallback;destruct (lt_dec k (length xs)) as [L|L].
 - intro I;apply le_n_S,member_bound,in_or_app;right;apply in_flat_map;eexists;split;[apply nth_In,L|exact I].
 - rewrite nth_overflow by lia;cbn;contradiction. Qed.
Definition rename (pub:list nat) base i:=if i<?length pub then nth i pub 0 else base+i.
Lemma public_name ps b i : i<length ps->rename ps b i=nth i ps 0.
Proof. unfold rename;destruct (Nat.ltb_spec0 i (length ps));lia. Qed.
Lemma private_name ps b i : length ps<=i->rename ps b i=b+i.
Proof. unfold rename;destruct (Nat.ltb_spec0 i (length ps));lia. Qed.
Lemma identity_at ds pub xs left right i j : pool ds pub xs<=left->pool ds pub xs<=right->
 (rename pub left i=rename pub left j <-> rename pub right i=rename pub right j).
Proof. intros L R;unfold rename;destruct (Nat.ltb_spec0 i (length pub)) as [I|I],(Nat.ltb_spec0 j (length pub)) as [J|J].
 - reflexivity.
 - pose proof (public_bound ds pub xs _ (nth_In pub 0 I));lia.
 - pose proof (public_bound ds pub xs _ (nth_In pub 0 J));lia.
 - lia. Qed.
Lemma composed_name outer base inner next i : length outer<=next->
 rename outer base (rename inner next i)=rename (map (rename outer base) inner) (base+next) i.
Proof. intro B;destruct (lt_dec i (length inner)) as [I|I].
 - rewrite (public_name inner next i I),(public_name (map _ inner) (base+next) i) by (rewrite length_map;lia).
   rewrite <-(map_nth (rename outer base) inner 0 i);apply nth_indep;now rewrite length_map.
 - rewrite (private_name inner next i) by lia;rewrite (private_name outer base (next+i)) by lia.
   rewrite (private_name (map _ inner) (base+next) i) by (rewrite length_map;lia);lia. Qed.
Definition opens body pub base xs:=Scoped.instance (rename pub base) (fallback xs) body.
Definition sealed arity body:=forall i,Conversion.free (fun _=>[]) body i->i<arity.
Theorem opens_agree ds body pub xs left right (children:nat->Scoped.expr) :
 sealed (length pub) body -> pool ds pub xs<=left -> pool ds pub xs<=right ->
 (forall k,equivalent ds (fallback xs k) (children k)=true) ->
 equivalent ds (opens body pub left xs) (Scoped.instance (rename pub right) children body)=true.
Proof. intros Closed L R A;apply (apply_template ds (fun i=>length pub<=?i) (fun _=>True));auto.
 - intros;apply (identity_at ds pub xs);assumption.
 - intros i _ D;apply Nat.leb_gt in D;now rewrite !public_name.
 - intros i k a _ P X;apply Nat.leb_le in P;rewrite !private_name by assumption.
   pose proof (argument_bound ds pub xs k a X);lia.
 - intros i I;apply Nat.leb_gt,Closed,I. Qed.

Lemma instance_names l r args body : (forall i,l i=r i) ->
 Scoped.instance l args body=Scoped.instance r args body.
Proof. intro E;induction body;cbn [Scoped.instance];rewrite ?IHbody,?IHbody1,?IHbody2,?E;reflexivity. Qed.

(** The outer interval is chosen above the entire finite caller arena.
    Private names from the inner template therefore lie in a disjoint
    interval even when a caller reuses the same child in two positions. *)
Theorem nested ds outer base actuals body pub next src dst left :
 let mapped:=map (rename outer base) pub in
 sealed (length pub) body -> length outer<=next ->
 pool ds mapped dst<=left -> pool ds mapped dst<=base ->
 (forall k,equivalent ds (fallback dst k)
   (Scoped.instance (rename outer base) actuals (fallback src k))=true) ->
 equivalent ds (opens body mapped left dst)
   (Scoped.instance (rename outer base) actuals (opens body pub next src))=true.
Proof. intros mapped Closed B L R K;unfold opens at 2;rewrite compose.
 replace (Scoped.instance (fun i=>rename outer base (rename pub next i))
   (fun k=>Scoped.instance (rename outer base) actuals (fallback src k)) body) with
 (Scoped.instance (rename mapped (base+next))
   (fun k=>Scoped.instance (rename outer base) actuals (fallback src k)) body).
 - apply opens_agree;auto;[unfold mapped;rewrite length_map;exact Closed|lia].
 - apply instance_names;intro i;symmetry;now apply composed_name. Qed.
Print Assumptions nested.

(** A postorder view of a hash-consed MM0 declaration. An operation's bound
    operands have already been required to be raw atoms. Their keys stay
    separate from the regular holes that the operation closes under binders. *)
Inductive instruction:=hole (slot:nat) | name_at (atom:nat) |
 invoke (body:Scoped.expr) (atoms operands:list nat).
Definition legal n x:=match x with hole _=>True |name_at i=>i<n |invoke b ps _=>
 sealed (length ps) b /\ Forall (fun i=>i<n) ps end.
Record snapshot:=Snapshot { values:nat->Scoped.expr; count:nat; high:nat }.
Definition initial:=Snapshot (fun _=>Scoped.symbol 0) 0 0.
Definition save s t ceiling:=Snapshot (fun i=>if i=?count s then t else values s i)
 (S(count s)) (max (high s) ceiling).
Definition evaluate ds floor (atom:nat->nat) (param:nat->Scoped.expr) s x:=match x with
| hole k=>save s (param k) 0 |name_at i=>save s (Scoped.atom (atom i)) 0
| invoke b ps ids=>let pub:=map atom ps in let args:=map (values s) ids in
 let base:=pool ds pub args in save s (opens b pub (max floor base) args) base end.
Definition scan ds floor atom param:=fold_left (evaluate ds floor atom param).
Definition together ds ren args s t :=count s=count t /\ forall i,
 equivalent ds (values t i) (Scoped.instance ren args (values s i))=true.
Lemma save_pair ds ren args s t a b u v : together ds ren args s t ->
 equivalent ds b (Scoped.instance ren args a)=true ->together ds ren args (save s a u) (save t b v).
Proof. intros [N E] H;split;[cbn;congruence|];intro i;cbn [save values];rewrite N;
 destruct Nat.eqb;auto. Qed.
Lemma maximum_scan ds floor atom param prog s : high s<=high(scan ds floor atom param prog s).
Proof. revert s;induction prog as [|x prog IH];intro s;[reflexivity|].
 change (high s<=high(scan ds floor atom param prog (evaluate ds floor atom param s x))).
 eapply Nat.le_trans;[|apply IH];destruct x;apply Nat.le_max_l. Qed.
Lemma same_binders actual outer ps : Forall (fun i=>i<length actual) ps ->
 map (fun i=>nth i actual 0) ps=map (rename actual outer) ps.
Proof. induction 1;cbn;[reflexivity|rewrite IHForall;f_equal;now rewrite public_name]. Qed.
Lemma fallbacks ds ren actual s t ids k : together ds ren actual s t ->
 equivalent ds (fallback (map (values t) ids) k)
 (Scoped.instance ren actual (fallback (map (values s) ids) k))=true.
Proof. intros [_ H];unfold fallback;destruct (nth_error ids k) as [v|] eqn:K.
 - pose proof (f_equal (option_map (values s)) K) as S;pose proof (f_equal (option_map (values t)) K) as T.
   rewrite <-nth_error_map in S,T;cbn in S,T;rewrite (nth_error_nth _ _ _ S),(nth_error_nth _ _ _ T);apply H.
 - apply nth_error_None in K;rewrite !nth_overflow by (rewrite length_map;lia);reflexivity. Qed.
Theorem scan_pair ds srcds callee floor actual_atoms args base prog : forall s t,
 Forall (legal (length actual_atoms)) prog ->
 together ds (rename actual_atoms base) args s t ->
 high (scan ds floor (fun i=>nth i actual_atoms 0) args prog t)<=base ->
 length actual_atoms<=callee ->
 together ds (rename actual_atoms base) args
   (scan srcds callee (fun i=>i) Scoped.formal prog s)
   (scan ds floor (fun i=>nth i actual_atoms 0) args prog t).
Proof. induction prog as [|x prog IH];intros s t F T C L;[exact T|].
 inversion F as [|? ? V Rest];subst.
 cbn [scan fold_left] in C|-*;apply IH;auto.
 destruct x as [k|i|b ps ids];cbn [evaluate].
 - apply save_pair;auto;apply reflex.
 - apply save_pair;auto;cbn [Scoped.instance];rewrite public_name by exact V;apply reflex.
 - destruct V as [B P];rewrite map_id;rewrite (same_binders _ base _ P).
   apply save_pair;auto.
   set (q:=pool ds (map (rename actual_atoms base) ps) (map (values t) ids)).
   assert (Q:q<=base).
   { pose proof (maximum_scan ds floor (fun i=>nth i actual_atoms 0) args prog
       (evaluate ds floor (fun i=>nth i actual_atoms 0) args t (invoke b ps ids))) as A.
     pose proof (Nat.le_trans _ _ _ A C) as Bound.
     cbn [evaluate save high] in Bound;rewrite (same_binders _ base _ P) in Bound;fold q in Bound;lia. }
   eapply nested;[exact B|eapply Nat.le_trans;[exact L|apply Nat.le_max_l]|apply Nat.le_max_r|exact Q|].
   intros k;now apply fallbacks. Qed.
Definition base_for ds floor atoms args program:=high(scan ds floor (fun i=>nth i atoms 0) args program initial).
Theorem declaration ds floor atoms args program : Forall (legal (length atoms)) program ->
 let target:=scan ds floor (fun i=>nth i atoms 0) args program initial in
 let source:=scan (fun _=>[]) (length atoms) (fun i=>i) Scoped.formal program initial in
 forall i,equivalent ds (values target i)
 (Scoped.instance (rename atoms (base_for ds floor atoms args program)) args (values source i))=true.
Proof. intros P;cbn zeta.
 assert (T:together ds (rename atoms (base_for ds floor atoms args program)) args initial initial)
 by (split;[reflexivity|intro;reflexivity]).
 apply (proj2 (scan_pair ds (fun _=>[]) (length atoms) floor atoms args
 (base_for ds floor atoms args program) program initial initial P T (Nat.le_refl _) (Nat.le_refl _))). Qed.
Print Assumptions declaration.
