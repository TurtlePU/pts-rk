From Stdlib Require Import List PeanoNat Bool Compare_dec Lia.
From PTSrk.MM0Compiler.Explicit Require Scoped Conversion ConversionReplay
  ReleaseMeaning Release ReleaseStep.
Import ListNotations.
Import ReleaseMeaning.

(** Reflection for the finite data of a declaration. Each proposal is
    ordinary data; a wrong dummy renaming, child or earlier law is rejected. *)
Definition expr_dec (a b:Scoped.expr) : {a=b}+{a<>b}.
Proof. decide equality;apply Nat.eq_dec. Defined.
Definition formula_dec (a b:formula) : {a=b}+{a<>b}.
Proof. decide equality;auto using expr_dec,Nat.eq_dec. Defined.
Definition same {A} (dec:forall a b:A,{a=b}+{a<>b}) a b:=if dec a b then true else false.
Lemma same_spec {A} d (x y:A) : same d x y=true <-> x=y.
Proof. unfold same;destruct (d x y);intuition congruence. Qed.
Definition mem i:=existsb (Nat.eqb i).
Lemma inside i xs : mem i xs=true <-> In i xs.
Proof. unfold mem;rewrite existsb_exists;split.
 - intros [x [I E]];apply Nat.eqb_eq in E;congruence.
 - intro H;exists i;split;auto;apply Nat.eqb_refl. Qed.
Definition includes xs ys:=forallb (fun k=>mem k ys) xs.
Lemma included xs ys : includes xs ys=true <-> incl xs ys.
Proof. unfold includes,incl;rewrite forallb_forall;setoid_rewrite inside;tauto. Qed.
Definition each n p := forallb p (seq 0 n).
Lemma each_at n p i : each n p=true -> i<n -> p i=true.
Proof. intros E I;apply (proj1 (forallb_forall _ _) E),in_seq;lia. Qed.
Definition at_expr xs i:=nth i xs (Scoped.symbol 0).
Definition at_name ns i:=nth i ns 0.
Definition clause_expr c k:=syntax (arena c k).
Record substitution:=Sub { names:list nat; values:list Scoped.expr; domain:list nat }.
Definition sub s:=Inst (at_name (names s)) (at_expr (values s)) (domain s).
Definition unique ks f (private:nat->bool) := forallb (fun i=>negb (private i) ||
  forallb (fun j=>negb (f i=?f j) || (i=?j)) ks) ks.
Lemma unique_at ks f p i j : unique ks f p=true -> In i ks -> In j ks ->
 p i=true -> f i=f j -> i=j.
Proof. intros U I J P E;apply (proj1 (forallb_forall _ _) U) in I.
 rewrite P in I;cbn in I;apply (proj1 (forallb_forall _ _) I) in J.
 rewrite E,Nat.eqb_refl in J;cbn in J;now apply Nat.eqb_eq. Qed.
Definition freshness c d s :=
 unique (domain s) (at_name (names s)) (fun _=>true) &&
 forallb (fun p=>includes (dependencies p) (domain s)) (parameters d) &&
 each (length (values s)) (fun k=>forallb (fun a=>negb (mem (at_name (names s) a)
   (Scoped.uses (deps c) (at_expr (values s) k))) || mem a (deps d k)) (domain s)).
Lemma fresh_sub c d s : freshness c d s=true -> fresh c d (sub s).
Proof. unfold freshness;rewrite !andb_true_iff;intros [[U D] A];constructor.
 - intros;apply (unique_at _ _ _ _ _ U);auto.
 - intros k a I. unfold deps in I. destruct (nth_error (parameters d) k) as [p|] eqn:E.
   + rewrite (nth_error_nth _ _ _ E) in I;apply nth_error_In in E.
     apply (proj1 (forallb_forall _ _) D) in E;apply (proj1 (included _ _) E),I.
   + apply nth_error_None in E;rewrite nth_overflow in I by lia;contradiction.
 - intros k a K V;cbn [sub operands frame rename_atom] in *.
   destruct (lt_dec k (length (values s))) as [L|L].
   + pose proof (each_at _ _ _ A L) as B;apply (proj1 (forallb_forall _ _) B) in K.
     rewrite (proj2 (inside _ _) V) in K;cbn in K;now apply inside.
   + unfold at_expr in V;rewrite nth_overflow in V by lia;contradiction.
Qed.
Definition actuals c d s args :=
 (length args=?length (parameters d)) && each (length args) (fun k=>
 match nth_error args k,nth_error (parameters d) k with Some j,Some p=>
 (sort_id (arena c j)=?parameter_sort p) && match bound_name p with
 | Some a=>same expr_dec (clause_expr c j) (Scoped.atom (at_name (names s) a))
 | None=>same expr_dec (at_expr (values s) k) (clause_expr c j) end |_,_=>false end).
Lemma actual_sub c d s args : actuals c d s args=true -> arguments c d (sub s) args.
Proof. unfold actuals,arguments;rewrite andb_true_iff,Nat.eqb_eq;intros [L E];split;auto.
 intros k j p J P;assert (K:k<length args) by (apply nth_error_Some;congruence).
 pose proof (each_at _ _ _ E K) as T;cbv beta in T;rewrite J,P,andb_true_iff,Nat.eqb_eq in T.
 destruct T as [Z T];split;auto;destruct (bound_name p);now apply same_spec in T. Qed.
Definition templ c d s a f :=
 (sort_id (arena c a)=?sort_id f) &&
 ScopedAlpha.equivalent (deps c) (clause_expr c a) (syntax (image (sub s) f)) &&
 includes (Scoped.uses (deps d) (syntax f)) (domain s).
Lemma template_sub c d s a f : templ c d s a f=true -> template c d (sub s) a f.
Proof. unfold templ,template,same_formula,within;rewrite !andb_true_iff,Nat.eqb_eq,included;auto. Qed.
Fixpoint both {A B} (f:A->B->bool) xs ys:=match xs,ys with
 | [],[]=>true | x::xs,y::ys=>f x y && both f xs ys|_,_=>false end.
Lemma all_pairs {A B} (f:A->B->bool) xs ys : both f xs ys=true ->
 Forall2 (fun x y=>f x y=true) xs ys.
Proof. revert ys;induction xs;intros [|y ys];cbn;try discriminate;auto;
 rewrite andb_true_iff;intros [];constructor;auto. Qed.

Record congruence:=Cong { skeleton:Scoped.expr; renaming:list nat; lefts:list Scoped.expr;
 rights:list Scoped.expr; children:list Mixed.pair }.
Definition congr c a b g :=
 let xs:=at_expr (lefts g) in let ys:=at_expr (rights g) in let r:=at_name (renaming g) in
 ScopedAlpha.equivalent (deps c) (clause_expr c a) (Scoped.instance r xs (skeleton g)) &&
 ScopedAlpha.equivalent (deps c) (clause_expr c b) (Scoped.instance r ys (skeleton g)) &&
 each (max (length (lefts g)) (length (rights g))) (fun k=>same expr_dec (xs k) (ys k) ||
   existsb (fun p=>same expr_dec (xs k) (clause_expr c (fst p)) &&
                   same expr_dec (ys k) (clause_expr c (snd p))) (children g)).
Lemma congr_parts c a b g : congr c a b g=true ->
 ConversionReplay.operand_views (deps c) (clause_expr c) a b (children g).
Proof. unfold congr;rewrite !andb_true_iff;intros [[L R] K].
 econstructor;[exact L|exact R|];intro k.
 destruct (lt_dec k (max (length (lefts g)) (length (rights g)))) as [V|V].
 - pose proof (each_at _ _ _ K V) as E;apply orb_true_iff in E as [X|X];[left;now apply same_spec in X|].
   apply existsb_exists in X as [[i j] [I X]];rewrite andb_true_iff,!same_spec in X;right;eauto.
 - left;unfold at_expr;rewrite !nth_overflow by lia;reflexivity. Qed.

Fixpoint free (ds:nat->list nat) (e:Scoped.expr) i:=match e with
 | Scoped.atom a=>a=?i |Scoped.formal k=>mem i (ds k)|Scoped.symbol _=>false
 |Scoped.ap f a=>free ds f i || free ds a i
 |Scoped.bind _ a t=>negb (a=?i) && free ds t i end.
Lemma free_spec ds e i : free ds e i=true <-> Conversion.free ds e i.
Proof. induction e;cbn.
 - apply Nat.eqb_eq.
 - apply inside.
 - intuition discriminate.
 - now rewrite orb_true_iff,IHe1,IHe2.
 - now rewrite andb_true_iff,negb_true_iff,Nat.eqb_neq,IHe. Qed.
Record unfolding:=Unfold { body:Scoped.expr; args:list Scoped.expr; deps_of:nat->list nat;
 result:list nat; dummies:list nat; before_names:list nat; after_names:list nat }.
Definition expansion c a m u:=
 let b:=body u in let kernel:=Conversion.names b in let priv i:=mem i (dummies u) in
 let l:=at_name (before_names u) in let r:=at_name (after_names u) in
 ScopedAlpha.equivalent (deps c) (clause_expr c a) (Scoped.instance l (at_expr (args u)) b) &&
 ScopedAlpha.equivalent (deps c) (clause_expr c m) (Scoped.instance r (at_expr (args u)) b) &&
 forallb (fun i=>negb (free (deps_of u) b i) || mem i (result u)) (Scoped.uses (deps_of u) b) &&
 forallb (fun i=>negb(priv i)) (result u) &&
 forallb (fun i=>priv i || (l i=?r i)) kernel && unique kernel l priv && unique kernel r priv &&
 forallb (fun i=>negb (priv i) || forallb (fun x=>
   negb (mem (l i) (Scoped.uses (deps c) x)) && negb (mem (r i) (Scoped.uses (deps c) x))) (args u)) kernel.
Lemma expands c a m u : expansion c a m u=true ->
 ConversionReplay.opened (deps c) (clause_expr c) a m.
Proof. unfold expansion;rewrite !andb_true_iff.
 intros [[[[[[[A B] bound] public] fixed] L] R] apart].
 eexists _,_;split;[exact A|];split;[exact B|].
 eapply ConversionReplay.expand with (known:=fun i=>In i (Conversion.names (body u)))
 (private:=fun i=>mem i (dummies u)) (dependencies:=deps_of u) (result:=result u)
 (body:=body u) (l:=at_name (before_names u)) (r:=at_name (after_names u)) (args:=at_expr (args u));[reflexivity|reflexivity|auto|..].
 - intros i I;pose proof (Conversion.free_occurs _ _ _ I) as X.
   apply (proj1 (forallb_forall _ _) bound) in X;rewrite (proj2 (free_spec _ _ _) I) in X;cbn in X;now apply inside.
 - intros i I;apply (proj1 (forallb_forall _ _) public) in I;now apply negb_true_iff.
 - intros i I P;apply (proj1 (forallb_forall _ _) fixed) in I;rewrite P in I;now apply Nat.eqb_eq.
 - intros;apply (unique_at _ _ _ _ _ L);auto.
 - intros;apply (unique_at _ _ _ _ _ R);auto.
 - intros i k x I P X. apply (proj1 (forallb_forall _ _) apart) in I;rewrite P in I;cbn in I.
   destruct (lt_dec k (length (args u))) as [K|K].
   + pose proof (nth_In (args u) (Scoped.symbol 0) K) as M;apply (proj1 (forallb_forall _ _) I) in M.
     apply andb_true_iff in M as [M N];apply negb_true_iff in M,N.
     split;intro Y;subst x;unfold at_expr in X;apply (proj2 (inside _ _)) in X;congruence.
   + unfold at_expr in X;rewrite nth_overflow in X by lia;contradiction. Qed.

(** These are proposals from lookup and macro matching. The decisions below
    derive every semantic premise from the earlier library and the clauses. *)
Record proposals:=Propose { at_site:clause->clause->list nat->option substitution;
 outputs:nat->list nat->option (list nat*nat); child:nat->nat->option congruence;
 opening:nat->nat->option unfolding }.
Definition site_of v : site:=fun c d args=>option_map sub (at_site v c d args).
Definition apply_at v ls c i args :=match lookup ls i,outputs v i args with
 | Some law,Some(hs,b)=>let d:=claim law in match at_site v c d args with Some s=>
   if actuals c d s args && freshness c d s && both (templ c d s) hs (map (arena d) (hypotheses d)) &&
      templ c d s b (arena d (conclusion d)) then Some(hs,b) else None |None=>None end
 | _,_=>None end.
Definition checked v ls c (d:ReleaseStep.arena):=ReleaseStep.Arena
 (ReleaseStep.arity d) (ReleaseStep.parameters d) (ReleaseStep.premises d)
 (ReleaseStep.make d) (ReleaseStep.new_atom d) (apply_at v ls c)
 (fun a b=>sort_id (arena c a)=?sort_id (arena c b))
 (fun a b=>match child v a b with Some g=>if congr c a b g then Some(children g) else None|_=>None end)
 (fun a m=>match opening v a m with Some u=>expansion c a m u|_=>false end).
Theorem checked_semantics v ls c d :
 semantics ls c (ReleaseStep.operations_of (checked v ls c d)) (site_of v).
Proof. constructor;cbn [ReleaseStep.operations_of checked ReleaseStep.instantiate ReleaseStep.sorted
 ReleaseStep.parts ReleaseStep.expands Mixed.application Mixed.same_sort Mixed.children Mixed.matches].
 - intros i args hs goal [_ [_ E]];unfold apply_at in E;destruct (lookup ls i) as [law|] eqn:L;try discriminate.
   destruct (outputs v i args) as [[ps b]|];try discriminate;destruct (at_site v c (claim law) args) as [s|] eqn:S;try discriminate.
   destruct (_ && _) eqn:T;inversion E;subst;repeat rewrite andb_true_iff in T;destruct T as [[[A F] P] G].
   exists law,(sub s);split;[reflexivity|];split;[unfold site_of;now rewrite S|].
   split;[now apply actual_sub|];split;[now apply fresh_sub|];split;[|now apply template_sub].
   apply all_pairs in P;induction P;constructor;auto using template_sub.
 - intros a b E;now apply Nat.eqb_eq.
 - intros a b ps;destruct (child v a b) as [g|];try discriminate;destruct (congr c a b g) eqn:E;intros H;inversion H;subst;now apply congr_parts.
 - intros a b;destruct (opening v a b) as [u|];try discriminate;apply expands. Qed.
Theorem sealed v ls c d initial ws rep p :
 ReleaseStep.seal (checked v ls c d) c initial ws rep=Some p ->
 Release.finished eq (site_of v) ls c p /\ map (fun op:Mixed.command*Mixed.event=>Release.word (fst op))
 (Release.commands p)=MMBRead.tokens ws.
Proof. apply ReleaseStep.sealed,checked_semantics. Qed.
Print Assumptions fresh_sub.
Print Assumptions expands.
Print Assumptions checked_semantics.
Print Assumptions sealed.
