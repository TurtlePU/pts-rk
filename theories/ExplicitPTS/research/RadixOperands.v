From Stdlib Require Import Arith.PeanoNat Lists.List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget CompactViews CompactMachine CompactScope ParallelJudgments.
From PTSrk.ExplicitPTS.research Require Import AdaptiveMarker RadixCatalog.
Import ListNotations.
Set Implicit Arguments.

(** Each application contributes its literal codomain. Each product
    declaration contributes its domain and codomain exactly once. *)
Fixpoint inline_operands (c:code) : list tree :=
  match c with
  | occurrence _ | sort_code _ => []
  | use_code _ a => inline_operands a
  | application_code _ b f a => mark 0 b :: inline_operands f ++ inline_operands a
  | product_code a b | lambda_code a _ b | cast_code a b _ _ =>
      inline_operands a ++ inline_operands b
  end.
Definition declared_operands (t:tree) :=
  match t with node prod_tag a b => [embed a;mark 0 b] | _=>[] end.
Fixpoint file_operands (f:library) :=
  match f with empty_lib=>[] | next_entry p c t=>
     declared_operands t ++ inline_operands c ++ file_operands p end.

Lemma mark_size b : forall k, size (mark k b)=size b.
Proof.
  induction b;intro d;cbn [mark size embed];auto.
  - destruct (Nat.compare k d);reflexivity.
Qed.
Lemma operand_app l r : operands_size(l++r)=operands_size l+operands_size r.
Proof. apply total_app. Qed.
Lemma inline_budget c : operands_size (inline_operands c)<=length_code c.
Proof.
  induction c;cbn [inline_operands length_code];rewrite ?operand_app;try lia;
  try solve [cbn [operands_size total map fold_right];lia].
  change (size (mark 0 B)+operands_size (inline_operands c1++inline_operands c2) <= S (size A + size B + length_code c1 + length_code c2)).
  rewrite mark_size,operand_app;lia.
Qed.
Lemma declared_budget t : operands_size(declared_operands t)<=size t.
Proof.
  destruct t as [r|i|k|[| |] a b];try (cbn;lia).
  change (size(embed a)+(size(mark 0 b)+0)<=S(size a+size b)).
  rewrite size_embed,mark_size;lia.
Qed.
Theorem file_operand_budget f : operands_size(file_operands f)<=words f.
Proof.
  induction f;[cbn;lia|]. cbn [file_operands words];rewrite !operand_app.
  pose proof (declared_budget statement);pose proof (inline_budget proof);lia.
Qed.

Definition candidate_ok pool q :=
  match q with descriptor _ (Some(beta b _))=>In(mark 0 b) pool | _=>True end.
Definition request_ok pool (P:tree->Prop) r :=
  match r with wants_type q (statement_field _) t=>candidate_ok pool q /\ In (embed t) pool /\ P t
  | _=>True end.
Definition directory_ok pool P (G:bank) := forall i a b, G i=node prod_tag a b ->
  In (embed a) pool /\ In (mark 0 b) pool /\ P a.

Lemma left_incl {A} (xs ys zs:list A) : incl (xs++ys) zs -> incl xs zs.
Proof. intros H a A0;apply H,in_or_app;auto. Qed.
Lemma right_incl {A} (xs ys zs:list A) : incl (xs++ys) zs -> incl ys zs.
Proof. intros H a A0;apply H,in_or_app;auto. Qed.
Lemma tail_incl {A} (a:A) xs ys : incl (a::xs) ys -> incl xs ys.
Proof. intros H b B;apply H;now right. Qed.

Lemma code_provenance c : forall pool P h L G, incl(inline_operands c) pool ->
 directory_ok pool P G ->
 candidate_ok pool (classifier (plan_code c h L G)) /\
 Forall (request_ok pool P) (obligations (plan_code c h L G)).
Proof.
  induction c;intros pool P h L G I D.
  - cbn [plan_code classifier obligations];split;[|constructor].
    destruct name;cbn [read_occ candidate_ok];try exact I.
    all:try exact Logic.I.
    destruct (_ <? _);exact Logic.I.
  - split;[exact Logic.I|constructor].
  - cbn [inline_operands] in I.
    destruct (IHc1 _ _ h L G (left_incl _ _ I) D) as [A B].
    destruct (IHc2 _ _ (S h) (store L h (erasure (plan_code c1 h L G))) G (right_incl _ _ I) D) as [C F].
    split;[exact Logic.I|now apply Forall_app].
  - cbn [inline_operands] in I.
    destruct (IHc1 _ _ h L G (left_incl _ _ I) D) as [LeftGood X].
    destruct (IHc2 _ _ (S h) (store L h (erasure (plan_code c1 h L G))) G (right_incl _ _ I) D) as [C Y].
    split;[exact Logic.I|]. cbn [plan_code obligations];constructor;[exact Logic.I|].
    constructor;[exact Logic.I|now apply Forall_app].
  - cbn [inline_operands] in I. pose proof (tail_incl I) as Tail.
    destruct (IHc1 _ _ h L G (left_incl _ _ Tail) D) as [LeftGood X].
    destruct (IHc2 _ _ h L G (right_incl _ _ Tail) D) as [C Y].
    split;[apply I;now left|]. cbn [plan_code obligations];constructor;[exact Logic.I|].
    constructor;[exact Logic.I|now apply Forall_app].
  - cbn [inline_operands] in I.
    destruct (IHc1 _ _ h L G (left_incl _ _ I) D) as [LeftGood X].
    destruct (IHc2 _ _ h L G (right_incl _ _ I) D) as [C Y].
    split;[exact Logic.I|]. cbn [plan_code obligations].
    do 4 (constructor;[exact Logic.I|]);now apply Forall_app.
  - destruct (IHc _ _ h L G I D) as [LeftGood X].
    cbn [plan_code]. destruct (G id) as [r|u|k|[| |] d b] eqn:E;
      try (split;[exact Logic.I|constructor;[exact Logic.I|exact X]]).
    destruct (D id d b E) as [U [V W]];split;[exact V|].
    constructor;[exact (conj LeftGood (conj U W))|exact X].
Qed.

Definition domain_obeys (P:tree->Prop) t :=
  match t with node prod_tag a _ => P a | _ => True end.
Fixpoint statements_obey (P:tree->Prop) f :=
  match f with empty_lib=>True | next_entry prev _ T => statements_obey P prev /\ domain_obeys P T end.

Theorem file_provenance f : forall pool P, incl(file_operands f) pool -> statements_obey P f ->
 directory_ok pool P (declarations f) /\ Forall (request_ok pool P) (requests f).
Proof.
  induction f as [|prev IH c T];intros pool P Inc Valid.
  - split;[intros i a b E;discriminate|constructor].
  - cbn [file_operands] in Inc;destruct Valid as [W F].
    pose proof (left_incl _ _ Inc) as Decl; pose proof (right_incl _ _ Inc) as Rest.
    destruct (IH pool P (right_incl _ _ Rest) W) as [G Rs].
    destruct (@code_provenance c pool P 0 blank_bank _ (left_incl _ _ Rest) G) as [Cl R].
    split.
    + intros i a b H;cbn [declarations] in H;unfold store in H.
      destruct (_ =? _) eqn:E;[subst T|now apply (G i)].
      split;[apply Decl;now left|split;[apply Decl;right;now left|exact F]].
    + cbn [requests];constructor;[exact Logic.I|now apply Forall_app].
Qed.

Lemma ordinary_statements f : statements_obey (fun _=>True) f.
Proof. induction f;[exact I|split;[assumption|destruct statement as [r|i|k|[| |] a b];exact I]]. Qed.
Theorem request_operands f o b v j T :
 In (wants_type (descriptor o (Some (beta b v))) (statement_field j) T) (requests f) ->
 In (mark 0 b) (file_operands f) /\ In (embed T) (file_operands f).
Proof.
  intro Req;destruct (@file_provenance f _ _ (incl_refl _) (ordinary_statements f)) as [_ F].
  rewrite Forall_forall in F;specialize (F _ Req);destruct F as [A [B _]];auto.
Qed.

Lemma scoped_closed t : forall g h,scoped_tree g h t=true -> closed h t.
Proof. induction t;intros g h H;cbn [scoped_tree scoped_name closed] in *;try exact I.
  - now apply Nat.ltb_lt.
  - apply andb_true_iff in H as [A B];split;eauto.
Qed.
Lemma closed_domains f : scoped_file f=true -> statements_obey (closed 0) f.
Proof.
  induction f;[intros;exact I|]. cbn [scoped_file];rewrite !andb_true_iff.
  intros [[W C] T];split;[now apply IHf|].
  pose proof (@scoped_closed statement _ _ T) as H.
  destruct statement as [r|i|k|[| |] a b];try exact I;apply H.
Qed.
Theorem request_domain_closed f q j T :
 scoped_file f=true -> In(wants_type q (statement_field j) T) (requests f) -> closed 0 T.
Proof.
  intros S H; destruct (@file_provenance f _ _ (incl_refl _) (@closed_domains f S)) as [_ F].
  rewrite Forall_forall in F;specialize (F _ H);exact (proj2 (proj2 F)).
Qed.

Print Assumptions file_operand_budget.
Print Assumptions request_operands.
Print Assumptions request_domain_closed.
