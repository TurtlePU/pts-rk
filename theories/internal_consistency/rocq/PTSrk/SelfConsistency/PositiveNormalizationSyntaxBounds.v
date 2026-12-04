(** Syntax envelopes and declared primitive charges for positive-certificate
    execution. The original annotated substitution and renaming are retained.
    Runtime's constructor/word-operation semantics charges binder lifting;
    these are not Rocq execution-time or bit-complexity theorems. encodingSize
    counts numerical labels by value. The final serialization bound concerns
    data size only, and no native auxiliary-witness bound is asserted. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith NArith.Nnat PArith.Pnat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates.

Module PositiveNormalizationSyntaxBounds.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Lemma encoding_positive n (t:Term nat n) : 1 <= encodingSize t.
Proof. destruct t;cbn[encodingSize];lia. Qed.

Lemma nodes_encoding n (t:Term nat n) : nodes t <= encodingSize t.
Proof. induction t;cbn[nodes encodingSize];lia. Qed.

Theorem encoding_rename m (t:Term nat m) : forall n (rho:Fin m->Fin n) K,
  (forall i,indexSize(rho i)<=indexSize i+K) ->
  encodingSize(rename rho t)<=encodingSize t+K*nodes t.
Proof.
 induction t;intros n' rho K HR;cbn[rename encodingSize nodes].
 - lia.
 - assert(HW:forall i,indexSize(weak rho i)<=indexSize i+K).
   { intro i;dependent elimination i as[fzero|fsucc j];cbn[weak fin_match indexSize];[lia|change(S(indexSize(rho j))<=S(indexSize j)+K);specialize(HR j);lia]. }
   specialize(IHt1 _ rho K HR);specialize(IHt2 _ (weak rho) K HW);lia.
 - specialize(HR f);lia.
 - assert(HW:forall i,indexSize(weak rho i)<=indexSize i+K).
   { intro i;dependent elimination i as[fzero|fsucc j];cbn[weak fin_match indexSize];[lia|change(S(indexSize(rho j))<=S(indexSize j)+K);specialize(HR j);lia]. }
   specialize(IHt1 _ rho K HR);specialize(IHt2 _ (weak rho) K HW);lia.
 - specialize(IHt1 _ rho K HR);specialize(IHt2 _ rho K HR);lia.
Qed.

Corollary encoding_shift n (t:Term nat n) :
  encodingSize(shift t)<=encodingSize t+nodes t.
Proof.
 pose proof(encoding_rename n t (S n) fsucc 1 ltac:(intro i;cbn[indexSize];lia))as H.
 rewrite Nat.mul_1_l in H;exact H.
Qed.

Lemma transpose_envelope m n (sigma:Fin m->Term nat n) N B :
  1<=N -> 1<=B ->
  (forall i,nodes(sigma i)<=N /\ encodingSize(sigma i)<=B+indexSize i) ->
  forall i,nodes(transpose sigma i)<=N /\
    encodingSize(transpose sigma i)<=B+N+indexSize i.
Proof.
 intros HN HB HS i;dependent elimination i as[fzero|fsucc j].
 - cbn[transpose fin_match nodes encodingSize indexSize];lia.
 - change(nodes(shift(sigma j))<=N /\
     encodingSize(shift(sigma j))<=B+N+S(indexSize j)).
   specialize(HS j);pose proof(encoding_shift _ (sigma j)).
   assert(E:nodes(shift(sigma j))=nodes(sigma j))by apply nodes_rename.
   rewrite E;lia.
Qed.

Theorem encoding_replace m (t:Term nat m) : forall n (sigma:Fin m->Term nat n) N B,
  1<=N -> 1<=B ->
  (forall i,nodes(sigma i)<=N /\ encodingSize(sigma i)<=B+indexSize i) ->
  encodingSize(replace sigma t)<=encodingSize t*(B+N*nodes t).
Proof.
 induction t;intros n' sigma N B HN HB HS;cbn[replace encodingSize nodes].
 - nia.
 - specialize(IHt1 _ sigma N B HN HB HS).
   specialize(IHt2 _ (transpose sigma) N (B+N) HN ltac:(lia)
     (transpose_envelope _ _ sigma N B HN HB HS)).
   pose proof(encoding_positive _ t1);pose proof(encoding_positive _ t2);nia.
 - specialize(HS f);nia.
 - specialize(IHt1 _ sigma N B HN HB HS).
   specialize(IHt2 _ (transpose sigma) N (B+N) HN ltac:(lia)
     (transpose_envelope _ _ sigma N B HN HB HS)).
   pose proof(encoding_positive _ t1);pose proof(encoding_positive _ t2);nia.
 - specialize(IHt1 _ sigma N B HN HB HS).
   specialize(IHt2 _ sigma N B HN HB HS).
   pose proof(encoding_positive _ t1);pose proof(encoding_positive _ t2);nia.
Qed.

Lemma push_nodes m n (u:Term nat n) : forall i:Fin(S m+n),
  nodes(@push nat m n u i)<=nodes u.
Proof.
 induction m;intro i;dependent elimination i as[fzero|fsucc j].
 - change(nodes u<=nodes u);lia.
 - change(1<=nodes u);apply nodes_positive.
 - change(1<=nodes u);apply nodes_positive.
 - change(nodes(shift(@push nat m n u j))<=nodes u).
   unfold shift;rewrite nodes_rename;apply IHm.
Qed.

Lemma push_encoding m n (u:Term nat n) : forall i:Fin(S m+n),
  encodingSize(@push nat m n u i)<=encodingSize u+m*nodes u+1+indexSize i.
Proof.
 induction m;intro i;dependent elimination i as[fzero|fsucc j].
 - change(encodingSize u<=encodingSize u+0*nodes u+1+1);lia.
 - change(S(indexSize j)<=encodingSize u+0*nodes u+1+S(indexSize j));lia.
 - change(2<=encodingSize u+S m*nodes u+1+1);lia.
 - change(encodingSize(shift(@push nat m n u j))<=encodingSize u+S m*nodes u+1+S(indexSize j)).
   pose proof(IHm j);pose proof(encoding_shift _ (@push nat m n u j)).
   pose proof(push_nodes m n u j);nia.
Qed.

Theorem nodes_subst_at m n (t:Term nat(S m+n))(u:Term nat n) :
  nodes(t ◁ᵢ u)<=nodes t*nodes u.
Proof. apply nodes_replace;[apply nodes_positive|apply push_nodes]. Qed.

Theorem encoding_subst_at m n (t:Term nat(S m+n))(u:Term nat n) :
  encodingSize(t ◁ᵢ u)<=
    encodingSize t*(encodingSize u+m*nodes u+1+nodes u*nodes t).
Proof.
 apply encoding_replace;[apply nodes_positive|lia|].
 intro i;split;[apply push_nodes|apply push_encoding].
Qed.

Corollary encoding_subst_at_uniform m n (t:Term nat(S m+n))(u:Term nat n) s :
  m<=s -> encodingSize t<=s -> encodingSize u<=s ->
  encodingSize(t ◁ᵢ u)<=s*(2*s*s+s+1).
Proof.
 intros HM HT HU;eapply Nat.le_trans;[apply encoding_subst_at|].
 apply Nat.mul_le_mono;[exact HT|].
 pose proof(nodes_encoding _ t);pose proof(nodes_encoding _ u).
 assert(H1:m*nodes u<=s*s)by(apply Nat.mul_le_mono;lia).
 assert(H2:nodes u*nodes t<=s*s)by(apply Nat.mul_le_mono;lia).
 nia.
Qed.

(** The cutoff environment itself is costed, including repeated shifts of
    the replacement under binders. This is the same liftSubst primitive as
    Runtime.replaceCosted, not a unit-cost substitution oracle. *)
Fixpoint push_costed (m:nat) {n}(u:Term nat n) :
  Fin(S m+n)->Term nat(m+n)*nat :=
 match m with
 |0=>fin_match (u,1)(fun i=>(var i,1))
 |S k=>liftSubst(push_costed k u)
 end.

Lemma push_costed_correct m n (u:Term nat n) i :
  fst(push_costed m u i)=@push nat m n u i.
Proof.
 revert i;induction m;intro i.
 - dependent elimination i;reflexivity.
 - change(fst(liftSubst(push_costed m u)i)=@push nat(S m)n u i).
   rewrite liftSubst_correct.
   dependent elimination i;cbn[transpose push fin_match];[reflexivity|now rewrite IHm].
Qed.

Lemma push_costed_bounds m n (u:Term nat n) : forall i,
  nodes(fst(push_costed m u i))<=nodes u /\
  snd(push_costed m u i)<=1+m*liftCharge(nodes u).
Proof.
 induction m;intro i.
 - dependent elimination i.
   + change(nodes u<=nodes u /\ 1<=1);lia.
   + change(1<=nodes u /\ 1<=1);pose proof(nodes_positive u);lia.
 - change(nodes(fst(liftSubst(push_costed m u)i))<=nodes u /\
     snd(liftSubst(push_costed m u)i)<=1+S m*liftCharge(nodes u)).
   pose proof(liftSubst_bounds (push_costed m u) (nodes u)
     (1+m*liftCharge(nodes u)) (nodes_positive u) ltac:(lia) IHm i)as H.
   split;[exact(proj1 H)|cbn[Nat.mul];lia].
Qed.

Definition subst_at_costed m n (t:Term nat(S m+n))(u:Term nat n) :=
  replaceCosted t(push_costed m u).

Theorem subst_at_costed_correct m n (t:Term nat(S m+n))(u:Term nat n) :
  fst(subst_at_costed m n t u)=t ◁ᵢ u.
Proof.
 unfold subst_at_costed,subst_at;rewrite replaceCosted_correct.
 apply replace_ext;apply push_costed_correct.
Qed.

Theorem subst_at_costed_bound m n (t:Term nat(S m+n))(u:Term nat n) :
  snd(subst_at_costed m n t u)<=
    nodes t*(1+(m+nodes t)*liftCharge(nodes u)).
Proof.
 pose proof(replaceCosted_bound t _ (push_costed m u) (nodes u)
   (1+m*liftCharge(nodes u)) (nodes_positive u) ltac:(lia)
   (push_costed_bounds m n u))as H.
 unfold subst_at_costed;nia.
Qed.

Theorem witness_target_nodes w : forall n(t v:Term nat n),
  witness_target t w=Some v -> nodes v<=nodes t*nodes t.
Proof.
 induction w as[da du|w IH];intros n t v H;destruct t;try discriminate.
 - destruct t1;try discriminate;inversion H;subst v.
   pose proof(nodes_subst t1_2 t2);cbn[nodes];nia.
 - cbn[witness_target]in H;destruct(witness_target t1 w)as[g|]eqn:E;try discriminate.
   inversion H;subst v;pose proof(IH _ _ _ E);cbn[nodes];nia.
Qed.

Theorem witness_target_encoding w : forall n(t v:Term nat n),
  witness_target t w=Some v -> encodingSize v<=encodingSize t^3.
Proof.
 induction w as[da du|w IH];intros n t v H;destruct t;try discriminate.
 - destruct t1;try discriminate;inversion H;subst v.
   pose proof(encoding_subst_at 0 n t1_2 t2)as HS.
   pose proof(nodes_encoding _ t1_2);pose proof(nodes_encoding _ t2).
   change(encodingSize(subst t1_2 t2)<=encodingSize t1_2*
     (encodingSize t2+0*nodes t2+1+nodes t2*nodes t1_2))in HS.
   eapply Nat.le_trans;[exact HS|].
   assert(HP:nodes t2*nodes t1_2<=encodingSize t2*encodingSize t1_2)
     by(apply Nat.mul_le_mono;apply nodes_encoding).
   eapply Nat.le_trans with(m:=encodingSize t1_2*(encodingSize t2+1+encodingSize t2*encodingSize t1_2)).
   + apply Nat.mul_le_mono_l;nia.
   + cbn[encodingSize Nat.pow];nia.
 - cbn[witness_target]in H;destruct(witness_target t1 w)as[g|]eqn:E;try discriminate.
   inversion H;subst v;pose proof(IH _ _ _ E);cbn[encodingSize Nat.pow]in *;nia.
Qed.

Fixpoint witness_depth(w:WCert) : nat :=
  match w with WBeta _ _=>1|WFunction v=>S(witness_depth v)end.
Fixpoint witness_target_costed {n}(t:Term nat n)(w:WCert) : option(Term nat n)*nat :=
 match w with
 |WBeta _ _=>match t with
   |app(lam _ b)u=>let '(v,c):=substCosted b u in(Some v,S c)
   |_ =>(None,1)end
 |WFunction q=>match t with
   |app f u=>let '(out,c):=witness_target_costed f q in(option_map(fun g=>app g u)out,S c)
   |_ =>(None,1)end
 end.

Theorem witness_target_costed_correct w : forall n(t:Term nat n),
  fst(witness_target_costed t w)=witness_target t w.
Proof.
 induction w as[da du|w IH];intros n t;destruct t;try reflexivity.
 - destruct t1;try reflexivity;cbn[witness_target_costed witness_target].
   pose proof(substCosted_correct t1_2 t2);destruct(substCosted t1_2 t2);cbn in *;now f_equal.
 - cbn[witness_target_costed witness_target].
   pose proof(IH _ t1);destruct(witness_target_costed t1 w);cbn in *;now rewrite H.
Qed.

Definition target_primitive_bound N := 1+N*(1+N*liftCharge N).
Lemma target_primitive_positive N : 1<=target_primitive_bound N.
Proof. unfold target_primitive_bound;lia. Qed.
Lemma lift_charge_mono N M : N<=M -> liftCharge N<=liftCharge M.
Proof. intro H;unfold liftCharge;apply Nat.add_le_mono_r;apply Nat.mul_le_mono;lia. Qed.
Lemma target_primitive_mono N M : N<=M -> target_primitive_bound N<=target_primitive_bound M.
Proof.
 intro H;unfold target_primitive_bound;apply Nat.add_le_mono_l.
 apply Nat.mul_le_mono;[exact H|apply Nat.add_le_mono_l].
 apply Nat.mul_le_mono;[exact H|now apply lift_charge_mono].
Qed.

Theorem witness_target_costed_bound w : forall n(t:Term nat n),
  snd(witness_target_costed t w)<=witness_depth w*target_primitive_bound(nodes t).
Proof.
 induction w as[da du|w IH];intros n t;destruct t;
   cbn[witness_target_costed witness_depth snd];try(match goal with|-context[target_primitive_bound ?N]=>pose proof(target_primitive_positive N)end;nia).
 - destruct t1;cbn[witness_target_costed snd];try(match goal with|-context[target_primitive_bound ?N]=>pose proof(target_primitive_positive N)end;nia).
   pose proof(substCosted_bound t1_2 t2)as HC.
   destruct(substCosted t1_2 t2)as[v charge];cbn[fst snd]in HC.
   change(S charge<=1*target_primitive_bound(nodes(app(lam t1_1 t1_2)t2))).
   rewrite Nat.mul_1_l.
   eapply Nat.le_trans with(m:=1+nodes t1_2*(1+nodes t1_2*liftCharge(nodes t2)));[lia|].
   unfold target_primitive_bound;apply Nat.add_le_mono_l.
   apply Nat.mul_le_mono;[cbn[nodes];lia|apply Nat.add_le_mono_l].
   apply Nat.mul_le_mono;[cbn[nodes];lia|apply lift_charge_mono;cbn[nodes];lia].
 - pose proof(IH _ t1);pose proof(target_primitive_mono (nodes t1)(nodes(app t1 t2)) ltac:(cbn[nodes];lia)).
   pose proof(target_primitive_positive(nodes(app t1 t2))).
   destruct(witness_target_costed t1 w)as[out charge];cbn[fst snd]in *.
   assert(HM:witness_depth w*target_primitive_bound(nodes t1)<=
     witness_depth w*target_primitive_bound(nodes(app t1 t2)))
     by(apply Nat.mul_le_mono_l;assumption).
   change(S charge<=S(witness_depth w)*target_primitive_bound(nodes(app t1 t2)));nia.
Qed.

(** Binary finite-alphabet serialization is bounded by the coarser unary
    numerical-value encodingSize. No converse or bit-cost estimate is used. *)
Lemma positive_code_value_bound p : code_size(encode_positive p)<=2*Pos.to_nat p+1.
Proof.
 induction p;cbn[encode_positive code_size];rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;nia.
Qed.
Lemma nat_code_value_bound k : code_size(encode_nat k)<=2*k+1.
Proof.
 unfold encode_nat;pose proof(Nat2N.id k)as E;destruct(N.of_nat k)as[|p].
 - cbn in *;lia.
 - pose proof(positive_code_value_bound p);change(Pos.to_nat p=k)in E;lia.
Qed.
Lemma fin_number_indexSize n (i:Fin n) : S(fin_number i)=indexSize i.
Proof. induction i;cbn[fin_number indexSize];lia. Qed.
Theorem serialized_term_bound n(t:Term nat n) :
  code_size(encode_term t)<=3*encodingSize t.
Proof.
 induction t;cbn[encode_term code_size encodingSize];try lia.
 - match goal with|-context[encode_nat ?k]=>pose proof(nat_code_value_bound k)end;lia.
 - pose proof(nat_code_value_bound(fin_number f));pose proof(fin_number_indexSize _ f);lia.
Qed.

(** One local polynomial envelope for the declared primitives. This does not
    bound a complete all-stage worker or encode its admission resources. *)
Definition primitive_envelope s := 16*(S s)^5.
Lemma primitive_envelope_mono s t : s<=t -> primitive_envelope s<=primitive_envelope t.
Proof.
 intro H;unfold primitive_envelope;apply Nat.mul_le_mono_l.
 apply Nat.pow_le_mono_l;lia.
Qed.
Lemma primitive_envelope_inflation s : S s<=primitive_envelope s.
Proof. unfold primitive_envelope;cbn[Nat.pow];nia. Qed.

Theorem subst_at_charge_uniform m n(t:Term nat(S m+n))(u:Term nat n)s :
  m<=s -> encodingSize t<=s -> encodingSize u<=s ->
  snd(subst_at_costed m n t u)<=primitive_envelope s.
Proof.
 intros HM HT HU;eapply Nat.le_trans;[apply subst_at_costed_bound|].
 pose proof(nodes_encoding _ t);pose proof(nodes_encoding _ u).
 eapply Nat.le_trans with(m:=s*(1+2*s*liftCharge s)).
 - apply Nat.mul_le_mono;[lia|apply Nat.add_le_mono_l].
   apply Nat.mul_le_mono;[lia|apply lift_charge_mono;lia].
 - unfold primitive_envelope,liftCharge;cbn[Nat.pow];nia.
Qed.

Theorem target_charge_uniform w n(t:Term nat n)s :
  witness_depth w<=s -> encodingSize t<=s ->
  snd(witness_target_costed t w)<=primitive_envelope s.
Proof.
 intros HW HT;eapply Nat.le_trans;[apply witness_target_costed_bound|].
 eapply Nat.le_trans with(m:=s*target_primitive_bound s).
 - apply Nat.mul_le_mono;[exact HW|apply target_primitive_mono].
   pose proof(nodes_encoding _ t);lia.
 - unfold primitive_envelope,target_primitive_bound,liftCharge;cbn[Nat.pow];nia.
Qed.

Theorem rename_charge_uniform m(t:Term nat m)n(rho:Fin m->Fin n*nat)s :
  encodingSize t<=s -> (forall i,snd(rho i)<=s) ->
  snd(renameCosted t rho)<=primitive_envelope s.
Proof.
 intros HT HR;eapply Nat.le_trans;[exact(renameCosted_bound t n rho s HR)|].
 pose proof(nodes_encoding _ t).
 eapply Nat.le_trans with(m:=s*(s+s));[apply Nat.mul_le_mono;lia|].
 unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.

Theorem serialized_subst_uniform m n(t:Term nat(S m+n))(u:Term nat n)s :
  m<=s -> encodingSize t<=s -> encodingSize u<=s ->
  code_size(encode_term(t ◁ᵢ u))<=primitive_envelope s.
Proof.
 intros HM HT HU;eapply Nat.le_trans;[apply serialized_term_bound|].
 eapply Nat.le_trans with(m:=3*(s*(2*s*s+s+1))).
 - apply Nat.mul_le_mono_l;now apply encoding_subst_at_uniform.
 - unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.

Theorem serialized_target_uniform w n(t v:Term nat n)s :
  witness_target t w=Some v -> encodingSize t<=s ->
  code_size(encode_term v)<=primitive_envelope s.
Proof.
 intros HV HT;eapply Nat.le_trans;[apply serialized_term_bound|].
 eapply Nat.le_trans with(m:=3*s^3).
 - apply Nat.mul_le_mono_l;eapply Nat.le_trans;[exact(witness_target_encoding w n t v HV)|].
   now apply Nat.pow_le_mono_l.
 - unfold primitive_envelope;cbn[Nat.pow];nia.
Qed.

End PositiveNormalizationSyntaxBounds.
Print Assumptions PositiveNormalizationSyntaxBounds.encoding_subst_at.
Print Assumptions PositiveNormalizationSyntaxBounds.subst_at_costed_correct.
Print Assumptions PositiveNormalizationSyntaxBounds.subst_at_costed_bound.
Print Assumptions PositiveNormalizationSyntaxBounds.witness_target_costed_correct.
Print Assumptions PositiveNormalizationSyntaxBounds.witness_target_costed_bound.
Print Assumptions PositiveNormalizationSyntaxBounds.serialized_term_bound.
Print Assumptions PositiveNormalizationSyntaxBounds.subst_at_charge_uniform.
Print Assumptions PositiveNormalizationSyntaxBounds.target_charge_uniform.
Print Assumptions PositiveNormalizationSyntaxBounds.serialized_subst_uniform.
Print Assumptions PositiveNormalizationSyntaxBounds.serialized_target_uniform.
