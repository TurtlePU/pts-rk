(** An external non-erasing proof device. Keep stores discarded syntax in its
    original binder environment, and every later substitution traverses it.
    Erasure is the ORIGINAL annotated PTS syntax; no constructor or typing
    rule is added to that syntax. These raw projection and size theorems do
    not yet prove typed rank descent or certificate reconstruction. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.

Module PositiveNormalizationMemory.

Inductive memory (n:nat) : Type :=
| MSort : nat -> memory n
| MPi : memory n -> memory (S n) -> memory n
| MVar : Fin n -> memory n
| MLam : memory n -> memory (S n) -> memory n
| MApp : memory n -> memory n -> memory n
| Keep : memory n -> memory n -> memory n.
Arguments MSort {n} _.
Arguments MPi {n} _ _.
Arguments MVar {n} _.
Arguments MLam {n} _ _.
Arguments MApp {n} _ _.
Arguments Keep {n} _ _.

Fixpoint erase {n}(t:memory n):Term nat n :=
 match t with
 | MSort r=>𝓤 r |MPi A B=>Π(erase A)(erase B)|MVar i=>var i
 | MLam A b=>lam(erase A)(erase b)|MApp f u=>app(erase f)(erase u)
 | Keep t _=>erase t end.
Fixpoint embed {n}(t:Term nat n):memory n :=
 match t with
 | 𝓤 r=>MSort r |Π A B=>MPi(embed A)(embed B)|var i=>MVar i
 | lam A b=>MLam(embed A)(embed b)|app f u=>MApp(embed f)(embed u)end.

Fixpoint memory_rename {m n}(rho:Fin m->Fin n)(t:memory m):memory n :=
 match t with
 | MSort r=>MSort r |MPi A B=>MPi(memory_rename rho A)(memory_rename(weak rho)B)
 | MVar i=>MVar(rho i)
 | MLam A b=>MLam(memory_rename rho A)(memory_rename(weak rho)b)
 | MApp f u=>MApp(memory_rename rho f)(memory_rename rho u)
 | Keep t g=>Keep(memory_rename rho t)(memory_rename rho g)end.
Definition memory_shift {n}(t:memory n):memory(S n):=memory_rename fsucc t.
Definition memory_transpose {m n}(sigma:Fin m->memory n):Fin(S m)->memory(S n):=
 fin_match(MVar fzero)(fun i=>memory_shift(sigma i)).
Fixpoint memory_replace {m n}(sigma:Fin m->memory n)(t:memory m):memory n :=
 match t with
 | MSort r=>MSort r
 | MPi A B=>MPi(memory_replace sigma A)(memory_replace(memory_transpose sigma)B)
 | MVar i=>sigma i
 | MLam A b=>MLam(memory_replace sigma A)(memory_replace(memory_transpose sigma)b)
 | MApp f u=>MApp(memory_replace sigma f)(memory_replace sigma u)
 | Keep t g=>Keep(memory_replace sigma t)(memory_replace sigma g)end.
Definition memory_subst {n}(b:memory(S n))(u:memory n):memory n:=
 memory_replace(fin_match u(fun i=>MVar i))b.

Theorem erase_embed n(t:Term nat n):erase(embed t)=t.
Proof. induction t;cbn[embed erase];congruence. Qed.

Theorem erase_rename m(t:memory m):forall n(rho:Fin m->Fin n),
 erase(memory_rename rho t)=rename rho(erase t).
Proof. induction t;intros;cbn[memory_rename erase];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.

Lemma erase_transpose m n(sigma:Fin m->memory n)i:
 erase(memory_transpose sigma i)=transpose(fun j=>erase(sigma j))i.
Proof.
 dependent elimination i;cbn[memory_transpose transpose fin_match];[reflexivity|].
 unfold memory_shift,shift;apply erase_rename.
Qed.

Theorem erase_replace m(t:memory m):forall n(sigma:Fin m->memory n),
 erase(memory_replace sigma t)=replace(fun i=>erase(sigma i))(erase t).
Proof.
 induction t;intros;cbn[memory_replace erase replace];try rewrite IHt1;try rewrite IHt2;try reflexivity.
 all:f_equal;apply replace_ext;intro i;apply erase_transpose.
Qed.

Corollary erase_subst n(b:memory(S n))(u:memory n):
 erase(memory_subst b u)=subst(erase b)(erase u).
Proof.
 unfold memory_subst,subst;rewrite erase_replace;apply replace_ext.
 intro i;dependent elimination i;reflexivity.
Qed.

(** Keep-prefixes are propagated when looking for the active lambda. The
    annotation and argument of a contracted beta redex are both retained.
    The final zero-sort marker makes beta contraction strictly grow nodes. *)
Fixpoint memory_apply {n}(f u:memory n):memory n:=
 match f with
 | MLam A b=>Keep(Keep(Keep(memory_subst b u)A)u)(MSort 0)
 | Keep f g=>Keep(memory_apply f u)g
 | _=>MApp f u end.

Fixpoint memory_pass {n}(t:memory n):memory n:=
 match t with
 | MSort r=>MSort r |MVar i=>MVar i
 | MPi A B=>MPi(memory_pass A)(memory_pass B)
 | MLam A b=>MLam(memory_pass A)(memory_pass b)
 | MApp f u=>memory_apply(memory_pass f)(memory_pass u)
 | Keep t g=>Keep(memory_pass t)(memory_pass g)end.

Lemma erase_apply n(f:memory n):forall u,
 erase(memory_apply f u)=
 match erase f with lam A b=>subst b(erase u)|_=>app(erase f)(erase u)end.
Proof.
 induction f;intro u;cbn[memory_apply erase];try reflexivity.
 - apply erase_subst.
 - apply IHf1.
Qed.

Theorem erase_pass n(t:memory n):erase(memory_pass t)=greedy(erase t).
Proof.
 induction t;cbn[memory_pass erase greedy];try rewrite IHt1;try rewrite IHt2;try reflexivity.
 rewrite erase_apply,IHt1,IHt2;reflexivity.
Qed.

Fixpoint memory_nodes {n}(t:memory n):nat:=
 match t with MSort _|MVar _=>1
 |MPi A B|MLam A B=>1+memory_nodes A+memory_nodes B
 |MApp A B|Keep A B=>1+memory_nodes A+memory_nodes B end.

Lemma memory_nodes_positive n(t:memory n):1<=memory_nodes t.
Proof. destruct t;cbn[memory_nodes];lia. Qed.
Lemma embed_nodes n(t:Term nat n):memory_nodes(embed t)=nodes t.
Proof. induction t;cbn[embed memory_nodes nodes];lia. Qed.
Lemma erase_nodes n(t:memory n):nodes(erase t)<=memory_nodes t.
Proof. induction t;cbn[erase memory_nodes nodes];lia. Qed.
Lemma memory_rename_nodes m(t:memory m):forall n(rho:Fin m->Fin n),
 memory_nodes(memory_rename rho t)=memory_nodes t.
Proof. induction t;intros;cbn[memory_rename memory_nodes];try rewrite IHt1;try rewrite IHt2;reflexivity. Qed.

Lemma memory_replace_nodes m(t:memory m):forall n(sigma:Fin m->memory n)B,
 1<=B ->(forall i,memory_nodes(sigma i)<=B)->
 memory_nodes(memory_replace sigma t)<=memory_nodes t*B.
Proof.
 induction t;intros n' sigma B HB HS;cbn[memory_replace memory_nodes].
 - lia.
 - assert(HT:forall i,memory_nodes(memory_transpose sigma i)<=B).
   { intro i;dependent elimination i;cbn[memory_transpose fin_match memory_nodes];[exact HB|].
     unfold memory_shift;rewrite memory_rename_nodes;apply HS. }
   specialize(IHt1 _ sigma B HB HS);specialize(IHt2 _ (memory_transpose sigma)B HB HT);nia.
 - specialize(HS f);lia.
 - assert(HT:forall i,memory_nodes(memory_transpose sigma i)<=B).
   { intro i;dependent elimination i;cbn[memory_transpose fin_match memory_nodes];[exact HB|].
     unfold memory_shift;rewrite memory_rename_nodes;apply HS. }
   specialize(IHt1 _ sigma B HB HS);specialize(IHt2 _ (memory_transpose sigma)B HB HT);nia.
 - specialize(IHt1 _ sigma B HB HS);specialize(IHt2 _ sigma B HB HS);nia.
 - specialize(IHt1 _ sigma B HB HS);specialize(IHt2 _ sigma B HB HS);nia.
Qed.

Lemma memory_subst_nodes n(b:memory(S n))(u:memory n):
 memory_nodes(memory_subst b u)<=memory_nodes b*memory_nodes u.
Proof.
 unfold memory_subst;apply memory_replace_nodes;[apply memory_nodes_positive|].
 intro i;dependent elimination i;cbn[fin_match memory_nodes];[lia|apply memory_nodes_positive].
Qed.

Lemma memory_replace_inflation m(t:memory m):forall n(sigma:Fin m->memory n),
 memory_nodes t<=memory_nodes(memory_replace sigma t).
Proof.
 induction t;intros n' sigma;cbn[memory_replace memory_nodes].
 - lia.
 - specialize(IHt1 _ sigma);specialize(IHt2 _ (memory_transpose sigma));lia.
 - apply memory_nodes_positive.
 - specialize(IHt1 _ sigma);specialize(IHt2 _ (memory_transpose sigma));lia.
 - specialize(IHt1 _ sigma);specialize(IHt2 _ sigma);lia.
 - specialize(IHt1 _ sigma);specialize(IHt2 _ sigma);lia.
Qed.

Corollary memory_subst_inflation n(b:memory(S n))(u:memory n):
 memory_nodes b<=memory_nodes(memory_subst b u).
Proof. apply memory_replace_inflation. Qed.

Theorem beta_nodes_strict n(A:memory n)b u:
 memory_nodes(MApp(MLam A b)u)+2<=
 memory_nodes(Keep(Keep(Keep(memory_subst b u)A)u)(MSort 0)).
Proof. pose proof(memory_subst_inflation _ b u);cbn[memory_nodes];lia. Qed.

Theorem administrative_nodes n(f g u:memory n):
 memory_nodes(MApp(Keep f g)u)=memory_nodes(Keep(MApp f u)g).
Proof. cbn[memory_nodes];lia. Qed.

Theorem memory_apply_nodes n(f:memory n):forall u,
 memory_nodes(memory_apply f u)<=3*memory_nodes f*memory_nodes u.
Proof.
 induction f;intro u;pose proof(memory_nodes_positive _ u)as HU;
   cbn[memory_apply memory_nodes].
 - nia.
 - pose proof(memory_nodes_positive _ f1);pose proof(memory_nodes_positive _ f2);nia.
 - nia.
 - pose proof(memory_subst_nodes _ f2 u);pose proof(memory_nodes_positive _ f1);
   pose proof(memory_nodes_positive _ f2);nia.
 - pose proof(memory_nodes_positive _ f1);pose proof(memory_nodes_positive _ f2);nia.
 - specialize(IHf1 u);nia.
Qed.

Theorem memory_pass_nodes n(t:memory n):
 memory_nodes(memory_pass t)<=2^(2*memory_nodes t).
Proof.
 induction t;cbn[memory_pass memory_nodes];try (cbn;lia).
 all:try solve[pose proof(exponential_join (2*memory_nodes t1)(2*memory_nodes t2)
   ltac:(pose proof(memory_nodes_positive _ t1);lia)
   ltac:(pose proof(memory_nodes_positive _ t2);lia));
   assert(HJ:2^(S(2*memory_nodes t1+2*memory_nodes t2))<=
     2^(2*(1+memory_nodes t1+memory_nodes t2)))by(apply Nat.pow_le_mono_r;lia);lia].
 eapply Nat.le_trans;[apply memory_apply_nodes|].
 replace (2*(1+memory_nodes t1+memory_nodes t2))with
   (2+2*memory_nodes t1+2*memory_nodes t2)by lia.
 rewrite !Nat.pow_add_r;cbn[Nat.pow];nia.
Qed.

Definition memory_head_plain {n}(t:memory n):bool:=
 match t with MLam _ _|Keep _ _=>false|_=>true end.

Lemma memory_head_plain_erase n(t:memory n):memory_head_plain t=true->
 negb(isLambda(erase t))=true.
Proof. destruct t;intro H;try discriminate;reflexivity. Qed.

Fixpoint memory_normal {n}(t:memory n):bool:=
 match t with MSort _|MVar _=>true
 |MPi A B|MLam A B=>memory_normal A&&memory_normal B
 |MApp f u=>(memory_normal f&&memory_normal u)&&memory_head_plain f
 |Keep t g=>memory_normal t&&memory_normal g end.

Theorem normal_erase n(t:memory n):memory_normal t=true->normalb(erase t)=true.
Proof.
 induction t;cbn[memory_normal erase normalb];intro H;try reflexivity.
 all:repeat rewrite andb_true_iff in *;intuition eauto using memory_head_plain_erase.
Qed.

End PositiveNormalizationMemory.
Print Assumptions PositiveNormalizationMemory.erase_replace.
Print Assumptions PositiveNormalizationMemory.erase_pass.
Print Assumptions PositiveNormalizationMemory.beta_nodes_strict.
Print Assumptions PositiveNormalizationMemory.memory_pass_nodes.
Print Assumptions PositiveNormalizationMemory.normal_erase.
