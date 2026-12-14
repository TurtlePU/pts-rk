(** Compare the original and restricted name quantifiers in one R context.
    Original subformulas retain the interpretation from RankCut.Kernel. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Import Language.
From GenRule Require Rule.
From RankCut Require Kernel.
From RankExt Require Gate.
Import FirstOrder FunctionalSyntax ListNotations.
Inductive expr := old (p:Kernel.prop) | covers (i:nat) | bot | arrow(p q:expr)
 | both(p q:expr) | all(i:nat)(p:expr) | some(i:nat)(p:expr).
Definition notp p:=arrow p bot.
Definition andp p q:=notp(arrow p(notp q)).
Definition iffH p q:=andp(arrow p q)(arrow q p).
Fixpoint read {n}(v:nat->term n)p:formula n:=match p with
 | old a=>Kernel.read v a | covers i=>Gate.range(v i) | bot=>falsity
 | arrow a b=>implication(read v a)(read v b) | both a b=>conjunction(read v a)(read v b)
 | all i p=>universal(read(up v i)p) | some i p=>existential(read(up v i)p) end.
Fixpoint free i p:=match p with old a=>Kernel.free i a|covers j=>i=?j|bot=>false|
 arrow a b|both a b=>free i a||free i b|all j b|some j b=>negb(i=?j)&&free i b end.
Lemma natural {n m}(f:Fin n->term m)p v w (ok:forall j,tsubst f(v j)=w j):
 fsubst f(read v p)=read w p.
Proof. revert n m f v w ok;induction p;intros;cbn [read fsubst];try reflexivity.
 - apply Kernel.natural,ok.
 - now rewrite Gate.range_sub,ok.
 - f_equal;[apply IHp1|apply IHp2];apply ok.
 - f_equal;[apply IHp1|apply IHp2];apply ok.
 - f_equal;apply IHp;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift_tm,ok].
 - f_equal;apply IHp;intro j;unfold up,set;destruct(j=?i);[reflexivity|now rewrite lift_tm,ok].
Qed.
Lemma agree {n} p(v w:nat->term n)(ok:forall j,free j p=true->v j=w j):read v p=read w p.
Proof. revert n v w ok;induction p;intros;cbn [read];try reflexivity.
 - apply Kernel.agree,ok.
 - rewrite(ok i);[reflexivity|apply Nat.eqb_refl].
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply orb_true_iff;auto.
 - f_equal;[apply IHp1|apply IHp2];intros;apply ok;cbn [free];apply orb_true_iff;auto.
 - f_equal;apply IHp;intros j hit;unfold up,set;destruct(j=?i)eqn:E;auto;f_equal;apply ok;cbn [free];now rewrite E.
 - f_equal;apply IHp;intros j hit;unfold up,set;destruct(j=?i)eqn:E;auto;f_equal;apply ok;cbn [free];now rewrite E.
Qed.
Definition seq H p:=forall n v,@derives n (map(read v)H)(read v p).
Lemma mem H p (ok:In p H):seq H p.
Proof. intros n v;apply hypothesis,in_map,ok. Qed.
Lemma introA H p q:seq(p::H)q->seq H(arrow p q).
Proof. intros u n v;apply implication_intro,u. Qed.
Lemma applyA H p q:seq H(arrow p q)->seq H p->seq H q.
Proof. intros u t n v;exact(implication_elim _ _ _ _ (u n v)(t n v)). Qed.
Lemma have H p q:seq H p->seq(p::H)q->seq H q.
Proof. intros u t;apply(applyA _ p);[apply introA,t|exact u]. Qed.
Lemma generalize H i p(ne:existsb(free i)H=false):seq H p->seq H(all i p).
Proof. intros u n v;apply universal_intro;pose proof(u _ (up v i))as step.
 assert(ctx:map(read(up v i))H=map(frename fsucc)(map(read v)H)).
 { rewrite map_map;apply map_ext_in;intros a ha.
   rewrite <-(Rule.variable_formulas _ _ fsucc _ (fun j=>@eq_refl _ (variable(fsucc j)))).
   rewrite natural with(w:=fun k=>trename fsucc(v k)) by(intro;apply Rule.variable_terms;reflexivity).
   apply agree;intros j hit;unfold up,set;destruct(Nat.eqb_spec j i);auto;subst.
   exfalso;assert(existsb(free i)H=true)by(apply existsb_exists;exists a;auto);congruence. }
 rewrite <-ctx;exact step. Qed.
Lemma use_at H i p:seq H(all i p)->seq H p.
Proof. intros u n v;pose proof(universal_elim _ _ (read(up v i)p)(v i)(u n v))as x.
 unfold instantiate in x;erewrite natural in x;[exact x|intro j;unfold up,set;destruct(Nat.eqb_spec j i);subst;[reflexivity|apply instance_shift_term]].
Qed.
Lemma offer H i p:seq H p->seq H(some i p).
Proof. intros u n v;apply(existential_intro _ _ (read(up v i)p)(v i)).
 unfold instantiate;erewrite natural;[apply u|intro j;unfold up,set;destruct(Nat.eqb_spec j i);subst;[reflexivity|apply instance_shift_term]].
Qed.
Lemma dne H p:seq H(notp(notp p))->seq H p.
Proof. intros u n v;apply classical,u. Qed.
Lemma left H p q:seq H(both p q)->seq H p.
Proof. intros u n v;exact(conjunction_left _ _ _ _ (u n v)). Qed.
Lemma right H p q:seq H(both p q)->seq H q.
Proof. intros u n v;exact(conjunction_right _ _ _ _ (u n v)). Qed.
Lemma pair H p q:seq H p->seq H q->seq H(both p q).
Proof. intros u t n v;apply conjunction_intro;[apply u|apply t]. Qed.
Lemma hpair H p q:seq H p->seq H q->seq H(andp p q).
Proof. intros u t n v;apply implication_intro;eapply implication_elim;[eapply implication_elim;[apply here_rule|apply under,u]|apply under,t]. Qed.
Lemma hleft H p q:seq H(andp p q)->seq H p.
Proof. intros a n v;apply classical,implication_intro;eapply implication_elim;[apply under,a|].
 apply implication_intro,implication_intro;eapply implication_elim;[apply under,under,here_rule|apply under,here_rule]. Qed.
Lemma hright H p q:seq H(andp p q)->seq H q.
Proof. intros a n v;apply classical,implication_intro;eapply implication_elim;[apply under,a|].
 apply implication_intro,under,here_rule. Qed.
Definition member i r a h:=old(Kernel.edge i r a h).
Definition named small i r:=if small:bool then both(old(Kernel.named i r))(covers r) else old(Kernel.named i r).
Definition forall_name small i r p:=all i(all r(arrow(named small i r)p)).
Ltac hyp:=apply mem;repeat first [left;reflexivity|right].
Ltac take i r p small:=apply(applyA _ (named small i r));[apply(use_at _ r);apply(use_at _ i)|].
Ltac gen:=apply generalize;[reflexivity|].
Ltac assume:=apply introA.
