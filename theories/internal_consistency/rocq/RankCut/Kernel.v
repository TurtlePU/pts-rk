(** Named variables for reasoning about two-coordinate names in object R.
    Substitution here only renames a free register, with a checked freshness
    condition for each quantified inference. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
From GenRule Require Rule.
From UniformTest Require Order.
From HierarchyTest Require Graphs Language.
From RankCut Require Arithmetic.
Import FirstOrder FunctionalSyntax ListNotations.
Inductive rel := Id | Leq | Less | Name | Edge | Coord | Seg | Band | Digit | Floor.
Inductive prop := atom (k:rel)(a b c d:nat) | bot | arr(p q:prop) | meet(p q:prop)
 | join(p q:prop) | all(i:nat)(p:prop) | ex(i:nat)(p:prop).
Definition eqv x y := atom Id x y x y.
Definition leq x y := atom Leq x y x y.
Definition less x y := atom Less x y x y.
Definition named x h := atom Name x h x h.
Definition edge := atom Edge.
Definition never p := arr p bot.
Definition andH p q := never(arr p(never q)).
Definition exH i p := never(all i(never p)).
Definition read_atom {n}(k:rel)(a b c d:term n) := match k with
 | Id=>equal a b | Leq=>less_equal a b | Less=>Order.member a b | Name=>Arithmetic.name a b
 | Edge=>Graphs.member a b c d | Coord=>Arithmetic.coordinate a b | Seg=>Arithmetic.segment a
 | Band=>Graphs.band a b | Digit=>Arithmetic.digit a b | Floor=>Arithmetic.floor a b end.
Fixpoint read {n}(v:nat->term n) p := match p with
 | atom k a b c d=>read_atom k(v a)(v b)(v c)(v d)
 | bot=>falsity | arr a b=>implication(read v a)(read v b)
 | meet a b=>conjunction(read v a)(read v b)|join a b=>disjunction(read v a)(read v b)
 | all i a=>universal(read (up v i)a)|ex i a=>existential(read(up v i)a) end.
Definition at_sub {n m}(f:Fin n->term m) k a b c d :
 fsubst f(read_atom k a b c d)=read_atom k(tsubst f a)(tsubst f b)(tsubst f c)(tsubst f d).
Proof. destruct k;try reflexivity;[apply Arithmetic.name_sub|apply Language.edge_sub|apply Arithmetic.coordinate_sub|apply Arithmetic.segment_sub|apply Language.band_sub|apply Arithmetic.digit_sub|apply Arithmetic.floor_sub]. Qed.
Lemma natural p {n m}(f:Fin n->term m) v w
 (same:forall i,tsubst f(v i)=w i): fsubst f(read v p)=read w p.
Proof. revert n m f v w same;induction p;intros;cbn [read fsubst];try now rewrite ?IHp1 with(w:=w),?IHp2 with(w:=w).
 - now rewrite at_sub,!same.
 - f_equal;apply IHp;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift_tm,same].
 - f_equal;apply IHp;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift_tm,same].
Qed.
Fixpoint free i p := match p with atom _ a b c d=> (i=?a)||(i=?b)||(i=?c)||(i=?d)
 |bot=>false |arr a b|meet a b|join a b=>free i a||free i b
 |all j a|ex j a=>negb(i=?j)&&free i a end.
Lemma agree {n} p(v w:nat->term n)(ok:forall j,free j p=true->v j=w j) :
 read v p=read w p.
Proof. revert n v w ok;induction p;intros;cbn [read];try reflexivity.
 - f_equal;apply ok;cbn [free];rewrite ?Nat.eqb_refl;apply Bool.orb_true_iff || reflexivity;
   repeat rewrite Bool.orb_true_iff;tauto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply orb_true_iff;auto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply orb_true_iff;auto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply orb_true_iff;auto.
 - f_equal;apply IHp;intros j hit;unfold up,set;destruct(j=?i)eqn:E;auto;f_equal;apply ok;cbn [free];now rewrite E.
 - f_equal;apply IHp;intros j hit;unfold up,set;destruct(j=?i)eqn:E;auto;f_equal;apply ok;cbn [free];now rewrite E.
Qed.
Definition swap i j x := if x=?i then j else x.
Fixpoint sub i j p := match p with atom k a b c d=>atom k(swap i j a)(swap i j b)(swap i j c)(swap i j d)
 | bot=>bot|arr a b=>arr(sub i j a)(sub i j b)|meet a b=>meet(sub i j a)(sub i j b)
 |join a b=>join(sub i j a)(sub i j b)
 |all k a=>all k(if k=?i then a else sub i j a)|ex k a=>ex k(if k=?i then a else sub i j a) end.
Fixpoint safe i j p :=match p with all k a|ex k a=>(k=?i)||(negb(k=?j)&&safe i j a)
 |arr a b|meet a b|join a b=>safe i j a&&safe i j b|_=>true end.
Lemma opened {n} p(v:nat->term n)i j (ok:safe i j p=true):read(set v i(v j))p=read v(sub i j p).
Proof. revert n v i j ok;induction p;intros n' v x y ok;cbn [sub read safe] in *;try reflexivity.
 all: try solve [unfold swap,set;repeat destruct (_=?x);reflexivity].
 all: try solve [apply andb_true_iff in ok as [l r];now rewrite IHp1,IHp2].
 all: f_equal;destruct(i=?x)eqn:eqx;
  [apply Nat.eqb_eq in eqx;subst;apply agree;intros k _;unfold up,set;now destruct(k=?x)|];
 apply andb_true_iff in ok as [iy ok];apply negb_true_iff in iy;
 rewrite <-(IHp _ _ _ _ ok);apply agree;intros k _;unfold up,set;
 rewrite (Nat.eqb_sym y i),iy;destruct(k=?i)eqn:ki,(k=?x)eqn:kx;auto;
 apply Nat.eqb_eq in ki;apply Nat.eqb_eq in kx;apply Nat.eqb_neq in eqx;congruence.
Qed.
Definition seq ctx p := forall n(v:nat->term n),derives(map(read v)ctx)(read v p).
Lemma mem ctx p (inside:In p ctx):seq ctx p.
Proof. intros n v;apply hypothesis,in_map,inside. Qed.
Lemma introA ctx p q : seq(p::ctx)q ->seq ctx(arr p q).
Proof. intros h n v;apply implication_intro,h. Qed.
Lemma mp ctx p q :seq ctx(arr p q)->seq ctx p->seq ctx q.
Proof. intros a b n v;exact(implication_elim _ _ _ _ (a n v)(b n v)). Qed.
Definition clean j ctx:=negb(existsb(free j)ctx)=true.
Lemma upctx {n} ctx(v:nat->term n)i (fresh:clean i ctx):
 map(read(up v i))ctx=map(frename fsucc)(map(read v)ctx).
Proof. rewrite map_map;apply map_ext_in;intros p inside.
 rewrite <-(Rule.variable_formulas _ _ fsucc (fun i=>variable(fsucc i)) (fun _=>eq_refl)).
 rewrite natural with(w:=fun k=>trename fsucc(v k)) by(intro;apply Rule.variable_terms;reflexivity).
 apply agree;intros j hit;unfold up,set;destruct(Nat.eqb_spec j i);auto;subst.
 unfold clean in fresh;apply negb_true_iff in fresh;exfalso.
 assert(existsb(free i)ctx=true)by(apply existsb_exists;exists p;auto);congruence.
Qed.
Lemma introAll ctx i p (fresh:clean i ctx):seq ctx p->seq ctx(all i p).
Proof. intros h n v;apply universal_intro;rewrite <-(upctx ctx v i fresh);apply h. Qed.
Lemma inst {n} v i p (t:term n) :
 instantiate(read(up v i)p)t=read(set v i t)p.
Proof. apply natural;intro j;unfold up,set;destruct(j=?i);[reflexivity|apply instance_shift_term]. Qed.
Lemma takeAll ctx i j p (ok:safe i j p=true):seq ctx(all i p)->seq ctx(sub i j p).
Proof. intros h n v;rewrite <-(opened p v i j ok),<-inst;apply universal_elim,h. Qed.
Lemma giveEx ctx i j p (ok:safe i j p=true):seq ctx(sub i j p)->seq ctx(ex i p).
Proof. intros h n v;apply(existential_intro _ _ _ (v j));rewrite inst,opened by assumption;apply h. Qed.
Lemma useEx ctx i j p q (fresh:clean j(q::ctx))(apart:free j p=false)(ok:safe i j p=true):
 seq ctx(ex i p)->seq(sub i j p::ctx)q->seq ctx q.
Proof. intros src use n v;eapply existential_elim;[exact(src n v)|].
 pose (u:=up v j);pose proof(use _ u)as proof.
 pose proof(upctx(q::ctx)v j fresh)as fc;injection fc as goal context.
 unfold u in proof;cbn [map]in proof;rewrite goal,context in proof;rewrite <-(opened _ _ _ _ ok) in proof.
 assert(E:read(set u i(u j))p=read(up v i)p).
 { apply agree;intros k hit;unfold u,up,set;rewrite Nat.eqb_refl;destruct(k=?i);auto.
 destruct(Nat.eqb_spec k j);auto;subst;congruence. }
 unfold u in E;now rewrite E in proof.
Qed.
Lemma have ctx p q :seq ctx p->seq(p::ctx)q->seq ctx q.
Proof. intros h use;eapply mp;[apply introA,use|exact h]. Qed.
Ltac hyp := apply mem;cbn [In];tauto.
Ltac assume := apply introA.
Ltac arbitrary := apply introAll;[reflexivity|].
