(** Sequent combinators on named R formulas. Specialization and eigenvariable
    conditions are checked on syntax, including the quotient lookup binder. *)
From Stdlib Require Import List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From UniformTarget Require Cut.
Import ListNotations FirstOrder FunctionalSyntax.
Definition seq (H:list stmt) p := forall n (e:nat->term n), derives (map (fm e) H) (fm e p).
Lemma hyp H p : In p H -> seq H p.
Proof. intros h n e;apply hypothesis,in_map,h. Qed.
Lemma impI H p q : seq (p::H) q -> seq H (Arr p q).
Proof. intros h n e;apply implication_intro,h. Qed.
Lemma mp H p q : seq H (Arr p q) -> seq H p -> seq H q.
Proof. intros f u n e;exact (implication_elim _ _ _ _ (f n e)(u n e)). Qed.
Lemma pair H p q : seq H p -> seq H q -> seq H (Both p q).
Proof. intros a b n e;apply conjunction_intro;auto. Qed.
Lemma leftp H p q : seq H (Both p q) -> seq H p.
Proof. intros a n e;exact (conjunction_left _ _ _ _ (a n e)). Qed.
Lemma rightp H p q : seq H (Both p q) -> seq H q.
Proof. intros a n e;exact (conjunction_right _ _ _ _ (a n e)). Qed.
Lemma dne H p : seq (Not p::H) Bot -> seq H p.
Proof. intros a n e;apply classical,implication_intro,a. Qed.
Definition fresh i H := existsb (Cut.free i) H = false.
Lemma untouched {n} i H (e:nat->term n) t (F:fresh i H) :
  map (fm (set e i t)) H = map (fm e) H.
Proof. apply map_ext_in;intros p mem;apply Cut.fm_free;intros j hit.
 unfold set;destruct (j=?i) eqn:E;auto. apply Nat.eqb_eq in E;subst.
 exfalso;unfold fresh in F;assert (existsb (Cut.free i) H=true) by (apply existsb_exists;now exists p);congruence. Qed.
Definition raised {n} (e:nat->term n) i:=trename fsucc(e i).
Lemma up_ctx {n} i H (e:nat->term n) (F:fresh i H) :
 map (fm (up e i)) H=map (frename fsucc) (map(fm e)H).
Proof. unfold up;rewrite (untouched _ _ _ _ F),map_map;apply map_ext;intro p.
 symmetry;apply Cut.template_ren;reflexivity. Qed.
Lemma allI H i p : fresh i H -> seq H p -> seq H (All i p).
Proof. intros h f n e;apply universal_intro;rewrite <-(up_ctx i H e h);apply f. Qed.

Definition replace_var i j k := if k =? i then j else k.
Fixpoint et i j t := match t with V k=>V(replace_var i j k)|N k=>N k|Next u=>Next(et i j u)
 |Plus a b=>Plus(et i j a)(et i j b)|Times a b=>Times(et i j a)(et i j b) end.
Fixpoint sub i j p := match p with Eq a b=>Eq(et i j a)(et i j b)|Le a b=>Le(et i j a)(et i j b)
 |Bot=>Bot|Arr a b=>Arr(sub i j a)(sub i j b)|Both a b=>Both(sub i j a)(sub i j b)
 |Either a b=>Either(sub i j a)(sub i j b)
 |All k a=>All k(if k=?i then a else sub i j a)|Ex k a=>Ex k(if k=?i then a else sub i j a) end.
Fixpoint safe i j p := match p with All k a|Ex k a=>(k=?i)|| (negb(k=?j) && safe i j a)
 |Arr a b|Both a b|Either a b=>safe i j a && safe i j b|_=>true end.
Lemma term_at {n} (e:nat->term n) i j t : tm(set e i(e j))t=tm e(et i j t).
Proof. induction t as [k|k|u IH|a A b B|a A b B];cbn;try congruence. unfold set,replace_var;now destruct(k=?i). Qed.
Lemma formula_at p : forall n (e:nat->term n) i j, safe i j p=true ->
 fm(set e i(e j))p=fm e(sub i j p).
Proof. induction p;intros n' e x y h;cbn [safe] in h;cbn [sub fm];try now rewrite !term_at.
 all: try reflexivity.
 all: try solve [apply andb_true_iff in h as [a b];now rewrite IHp1,IHp2].
 all: f_equal;destruct(i=?x)eqn:ix.
 all: try solve [apply Nat.eqb_eq in ix;subst;apply fm_ext;intro k;unfold up,set;destruct(k=?x);reflexivity].
 all: apply andb_true_iff in h as [iy ok];apply negb_true_iff in iy;
 rewrite <-IHp by exact ok;apply fm_ext;intro k;unfold up,set;
 rewrite (Nat.eqb_sym y i),iy;destruct(k=?i)eqn:ki,(k=?x)eqn:kx;auto;
 apply Nat.eqb_eq in ki;apply Nat.eqb_eq in kx;apply Nat.eqb_neq in ix;congruence.
Qed.
Lemma allE H i j p : safe i j p=true -> seq H (All i p) -> seq H (sub i j p).
Proof. intros ok d n e;rewrite <-(formula_at _ _ _ _ _ ok);apply all_read,d. Qed.
Lemma exI H i j p : safe i j p=true -> seq H (sub i j p) -> seq H (Ex i p).
Proof. intros ok d n e;apply (ex_write _ e i p (e j));rewrite formula_at by exact ok;apply d. Qed.
Lemma exE H i j p q : fresh j (q::H) -> Cut.free j p=false -> safe i j p=true ->
 seq H (Ex i p) -> seq (sub i j p::H) q -> seq H q.
Proof. intros F freshp ok existence use n e. eapply existential_elim;[exact(existence n e)|].
 pose (v:=up e j). pose proof(use _ v) as d.
 assert (FC:map(fm v)(q::H)=map(frename fsucc)(map(fm e)(q::H))) by (apply up_ctx,F).
 injection FC as goal ctx. cbn [map] in d. rewrite goal,ctx in d.
 rewrite <-(formula_at p _ v _ _ ok) in d.
 assert (A: fm (set v i (v j)) p = fm(up e i)p).
 { apply Cut.fm_free;intros k free. unfold v,up,set;rewrite Nat.eqb_refl.
   destruct(k=?i)eqn:ki;auto. destruct(k=?j)eqn:kj;auto.
   apply Nat.eqb_eq in kj;subst;congruence. }
 rewrite A in d;exact d.
Qed.
