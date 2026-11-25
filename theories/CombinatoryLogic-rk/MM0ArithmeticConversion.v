From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction DefEq AbstractRewriting.
From PTSrk.Combinatory Require Import MM0ArithmeticSyntax MM0ArithmeticScope MM0ArithmeticOperations MM0ArithmeticOperationTraces MM0ArithmeticOperationGuards.
Import ListNotations.

(** Literal joint reduction/equality traces from PTSScopedConversion.mm1.
    The independent constructor view below is used to prove trace adequacy;
    neither its rules nor the numerical predicates contain native typing. *)
Module MM0ArithmeticConversion.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Module S := MM0ArithmeticScope.MM0ArithmeticScope.
Module O := MM0ArithmeticOperations.MM0ArithmeticOperations.
Module OT := MM0ArithmeticOperationTraces.MM0ArithmeticOperationTraces.
Module G := MM0ArithmeticOperationGuards.MM0ArithmeticOperationGuards.
Definition Endpoints n M N := S.Scoped n M /\ S.Scoped n N.
Inductive Red : nat -> nat -> nat -> Prop :=
| red_beta n D t x N : Endpoints n (A.application (A.abstraction D t) x) N ->
    O.Substituted 0 x t N -> Red n (A.application (A.abstraction D t) x) N
| red_pi_left n d e d1 : Endpoints n (A.product d e) (A.product d1 e) ->
    Red (n) d d1 -> Red n (A.product d e) (A.product d1 e)
| red_pi_right n d e e1 : Endpoints n (A.product d e) (A.product d e1) ->
    Red (S n) e e1 -> Red n (A.product d e) (A.product d e1)
| red_lam_left n d e d1 : Endpoints n (A.abstraction d e) (A.abstraction d1 e) ->
    Red (n) d d1 -> Red n (A.abstraction d e) (A.abstraction d1 e)
| red_lam_right n d e e1 : Endpoints n (A.abstraction d e) (A.abstraction d e1) ->
    Red (S n) e e1 -> Red n (A.abstraction d e) (A.abstraction d e1)
| red_app_left n d e d1 : Endpoints n (A.application d e) (A.application d1 e) ->
    Red (n) d d1 -> Red n (A.application d e) (A.application d1 e)
| red_app_right n d e e1 : Endpoints n (A.application d e) (A.application d e1) ->
    Red (n) e e1 -> Red n (A.application d e) (A.application d e1).
Inductive Equal (n : nat) : nat -> nat -> Prop :=
| equal_refl M : S.Scoped n M -> Equal n M M
| equal_step M N : Red n M N -> Equal n M N
| equal_sym M N : Equal n M N -> Equal n N M
| equal_trans M K N : Equal n M K -> Equal n K N -> Equal n M N.
Lemma red_endpoints n M N : Red n M N -> Endpoints n M N.
Proof. intro H; destruct H; assumption. Qed.
Lemma equal_endpoints n M N : Equal n M N -> Endpoints n M N.
Proof.
  intro H; induction H.
  - split; exact H.
  - exact (red_endpoints _ _ _ H).
  - destruct IHEqual; split; assumption.
  - destruct IHEqual1, IHEqual2; split; assumption.
Qed.
Lemma code_pi_inv n (m : Term nat n) D E :
  A.product D E=A.term_code m ->
  exists (d : Term nat n) (e : Term nat (S n)),
    m=Π d e /\ D=A.term_code d /\ E=A.term_code e.
Proof.
  dependent elimination m; cbn [A.term_code];
    unfold A.universe,A.variable,A.product,A.abstraction,A.application;
    intro H; apply A.list_code_injective in H; inversion H; subst; eauto.
Qed.
Lemma code_lam_inv n (m : Term nat n) D E :
  A.abstraction D E=A.term_code m ->
  exists (d : Term nat n) (e : Term nat (S n)),
    m=lam d e /\ D=A.term_code d /\ E=A.term_code e.
Proof.
  dependent elimination m; cbn [A.term_code];
    unfold A.universe,A.variable,A.product,A.abstraction,A.application;
    intro H; apply A.list_code_injective in H; inversion H; subst; eauto.
Qed.
Lemma code_app_inv n (m : Term nat n) D E :
  A.application D E=A.term_code m ->
  exists (d : Term nat n) (e : Term nat (n)),
    m=app d e /\ D=A.term_code d /\ E=A.term_code e.
Proof.
  dependent elimination m; cbn [A.term_code];
    unfold A.universe,A.variable,A.product,A.abstraction,A.application;
    intro H; apply A.list_code_injective in H; inversion H; subst; eauto.
Qed.
Theorem red_native n M N (H : Red n M N) :
  forall (m u : Term nat n), M=A.term_code m -> N=A.term_code u -> step nat n m u.
Proof.
  induction H; intros m u HM HN.
  - destruct (code_app_inv _ m _ _ HM) as [f [a [-> [HF HA]]]].
    destruct (code_lam_inv _ f _ _ HF) as [d [t0 [-> [HD HT]]]].
    subst; apply O.original_substitution_exact in H0.
    assert (u=subst t0 a) by (apply A.term_code_injective; congruence).
    subst; constructor.
  - destruct (code_pi_inv _ m _ _ HM) as [d0 [e0 [-> [HD HE]]]].
    destruct (code_pi_inv _ u _ _ HN) as [d2 [e2 [-> [HD2 HE2]]]].
    assert (e2=e0) by (apply A.term_code_injective; congruence).
    subst e2; apply step_pi_left; apply IHRed; congruence.
  - destruct (code_pi_inv _ m _ _ HM) as [d0 [e0 [-> [HD HE]]]].
    destruct (code_pi_inv _ u _ _ HN) as [d2 [e2 [-> [HD2 HE2]]]].
    assert (d2=d0) by (apply A.term_code_injective; congruence).
    subst d2; apply step_pi_right; apply IHRed; congruence.
  - destruct (code_lam_inv _ m _ _ HM) as [d0 [e0 [-> [HD HE]]]].
    destruct (code_lam_inv _ u _ _ HN) as [d2 [e2 [-> [HD2 HE2]]]].
    assert (e2=e0) by (apply A.term_code_injective; congruence).
    subst e2; apply step_lam_left; apply IHRed; congruence.
  - destruct (code_lam_inv _ m _ _ HM) as [d0 [e0 [-> [HD HE]]]].
    destruct (code_lam_inv _ u _ _ HN) as [d2 [e2 [-> [HD2 HE2]]]].
    assert (d2=d0) by (apply A.term_code_injective; congruence).
    subst d2; apply step_lam_right; apply IHRed; congruence.
  - destruct (code_app_inv _ m _ _ HM) as [d0 [e0 [-> [HD HE]]]].
    destruct (code_app_inv _ u _ _ HN) as [d2 [e2 [-> [HD2 HE2]]]].
    assert (e2=e0) by (apply A.term_code_injective; congruence).
    subst e2; apply step_app_left; apply IHRed; congruence.
  - destruct (code_app_inv _ m _ _ HM) as [d0 [e0 [-> [HD HE]]]].
    destruct (code_app_inv _ u _ _ HN) as [d2 [e2 [-> [HD2 HE2]]]].
    assert (d2=d0) by (apply A.term_code_injective; congruence).
    subst d2; apply step_app_right; apply IHRed; congruence.
Qed.
Lemma native_endpoints n (m u : Term nat n) : Endpoints n (A.term_code m) (A.term_code u).
Proof. split; apply S.scoped_code. Qed.
Theorem red_code n (m u : Term nat n) : step nat n m u -> Red n (A.term_code m) (A.term_code u).
Proof.
  intro H; induction H; cbn [A.term_code].
  - apply red_pi_left; [exact (native_endpoints _ (Π T U) (Π T' U)) | exact IHstep].
  - apply red_pi_right; [exact (native_endpoints _ (Π T U) (Π T U')) | exact IHstep].
  - apply red_lam_left; [exact (native_endpoints _ (lam T t) (lam T' t)) | exact IHstep].
  - apply red_lam_right; [exact (native_endpoints _ (lam T t) (lam T t')) | exact IHstep].
  - apply red_app_left; [exact (native_endpoints _ (app f t) (app f' t)) | exact IHstep].
  - apply red_app_right; [exact (native_endpoints _ (app f t) (app f t')) | exact IHstep].
  - apply red_beta; [exact (native_endpoints _ (app (lam T f) t) (subst f t)) |
      apply O.original_substitution_exact; reflexivity].
Qed.
Theorem equal_native n M N (H : Equal n M N) :
  forall (m u : Term nat n), M=A.term_code m -> N=A.term_code u -> def_equiv nat n m u.
Proof.
  induction H; intros m u HM HN.
  - assert (m=u) by (apply A.term_code_injective; congruence); subst; reflexivity.
  - apply eq_in; eapply red_native; eauto.
  - symmetry; eapply IHEqual; eauto.
  - destruct (S.scoped_reconstruct _ _ (proj2 (equal_endpoints _ _ _ H))) as [k HK].
    transitivity k; [eapply IHEqual1 | eapply IHEqual2]; eauto.
Qed.
Theorem equal_code n (m u : Term nat n) : def_equiv nat n m u -> Equal n (A.term_code m) (A.term_code u).
Proof.
  intro H; induction H.
  - constructor; apply S.scoped_code.
  - apply equal_trans with (K:=A.term_code y); [| exact IHRTC].
    destruct H; [apply equal_step | apply equal_sym, equal_step]; apply red_code; assumption.
Qed.

Definition RedRecord n M N := A.list_code [0;n;0;M;N].
Definition EqRecord n M N := A.list_code [1;n;0;M;N].
Definition field3 j := A.head (A.tail (A.tail (A.tail j))).
Definition field4 j := A.head (A.tail (A.tail (A.tail (A.tail j)))).
Definition BetaRoot M N :=
  M=A.application (S.first_field M) (S.second_field M) /\
  S.first_field M=A.abstraction (S.first_field (S.first_field M)) (S.second_field (S.first_field M)) /\
  G.Substituted 0 (S.second_field M) (S.second_field (S.first_field M)) N.
Definition LeftRule (ctor : nat->nat->nat) n M N l :=
  M=ctor (S.first_field M) (S.second_field M) /\
  N=ctor (S.first_field N) (S.second_field N) /\
  S.second_field M=S.second_field N /\
  S.member (RedRecord n (S.first_field M) (S.first_field N)) l.
Definition RightRule (ctor : nat->nat->nat) n M N l :=
  M=ctor (S.first_field M) (S.second_field M) /\
  N=ctor (S.first_field N) (S.second_field N) /\
  S.first_field M=S.first_field N /\
  S.member (RedRecord n (S.second_field M) (S.second_field N)) l.
Definition RedRule n M N l :=
  BetaRoot M N \/ LeftRule A.product n M N l \/ RightRule A.product (S n) M N l \/
  LeftRule A.abstraction n M N l \/ RightRule A.abstraction (S n) M N l \/
  LeftRule A.application n M N l \/ RightRule A.application n M N l.
Definition EqRule n M N l :=
  M=N \/ S.member (RedRecord n M N) l \/ S.member (EqRecord n N M) l \/
  exists K, S.member (EqRecord n M K) l /\ S.member (EqRecord n K N) l.
Definition ConversionRule j l :=
  Endpoints (S.first_field j) (field3 j) (field4 j) /\
  ((j=RedRecord (S.first_field j) (field3 j) (field4 j) /\
    RedRule (S.first_field j) (field3 j) (field4 j) l) \/
   (j=EqRecord (S.first_field j) (field3 j) (field4 j) /\
    EqRule (S.first_field j) (field3 j) (field4 j) l)).
Definition ReducesAt n M N := A.numerical_derives ConversionRule (RedRecord n M N).
Definition EquivalentAt n M N := A.numerical_derives ConversionRule (EqRecord n M N).
Definition ConversionListRule j xs := ConversionRule j (A.list_code xs).
Definition RedPremises n M N (xs:list nat) :=
  (exists D t x, M=A.application (A.abstraction D t) x /\ O.Substituted 0 x t N) \/
  (exists d e z, M=A.product d e /\ N=A.product z e /\ In (RedRecord (n) d z) xs) \/
  (exists d e z, M=A.product d e /\ N=A.product d z /\ In (RedRecord (S n) e z) xs) \/
  (exists d e z, M=A.abstraction d e /\ N=A.abstraction z e /\ In (RedRecord (n) d z) xs) \/
  (exists d e z, M=A.abstraction d e /\ N=A.abstraction d z /\ In (RedRecord (S n) e z) xs) \/
  (exists d e z, M=A.application d e /\ N=A.application z e /\ In (RedRecord (n) d z) xs) \/
  (exists d e z, M=A.application d e /\ N=A.application d z /\ In (RedRecord (n) e z) xs).
Definition EqPremises n M N (xs:list nat) :=
  M=N \/ In (RedRecord n M N) xs \/ In (EqRecord n N M) xs \/
  exists K, In (EqRecord n M K) xs /\ In (EqRecord n K N) xs.
Lemma first_universe a : S.first_field (A.universe a)=a.
Proof. apply S.first_field_list. Qed.
Lemma first_variable a : S.first_field (A.variable a)=a.
Proof. apply S.first_field_list. Qed.
Lemma first_product a b : S.first_field (A.product a b)=a.
Proof. apply S.first_field_list. Qed.
Lemma second_product a b : S.second_field (A.product a b)=b.
Proof. apply S.second_field_list. Qed.
Lemma first_abstraction a b : S.first_field (A.abstraction a b)=a.
Proof. apply S.first_field_list. Qed.
Lemma second_abstraction a b : S.second_field (A.abstraction a b)=b.
Proof. apply S.second_field_list. Qed.
Lemma first_application a b : S.first_field (A.application a b)=a.
Proof. apply S.first_field_list. Qed.
Lemma second_application a b : S.second_field (A.application a b)=b.
Proof. apply S.second_field_list. Qed.
Create Rewrite HintDb arithmetic_fields.
#[local] Hint Rewrite first_universe first_variable first_product second_product first_abstraction second_abstraction first_application second_application : arithmetic_fields.
Lemma red_rule_view n M N xs : RedRule n M N (A.list_code xs) <-> RedPremises n M N xs.
Proof.
  unfold RedRule, RedPremises, BetaRoot, LeftRule, RightRule.
  rewrite G.sub_exact, !S.member_code.
  split; intro H; destruct H as [H|[H|[H|[H|[H|[H|H]]]]]].
  - left; destruct H as [HM [HF HS]].
    exists (S.first_field (S.first_field M)),(S.second_field (S.first_field M)),(S.second_field M).
    split; congruence.
  - right; left; destruct H as [HM [HN [HE HC]]].
    exists (S.first_field M),(S.second_field M),(S.first_field N); repeat split; congruence.
  - right; right; left; destruct H as [HM [HN [HE HC]]].
    exists (S.first_field M),(S.second_field M),(S.second_field N); repeat split; congruence.
  - right; right; right; left; destruct H as [HM [HN [HE HC]]].
    exists (S.first_field M),(S.second_field M),(S.first_field N); repeat split; congruence.
  - right; right; right; right; left; destruct H as [HM [HN [HE HC]]].
    exists (S.first_field M),(S.second_field M),(S.second_field N); repeat split; congruence.
  - right; right; right; right; right; left; destruct H as [HM [HN [HE HC]]].
    exists (S.first_field M),(S.second_field M),(S.first_field N); repeat split; congruence.
  - right; right; right; right; right; right; destruct H as [HM [HN [HE HC]]].
    exists (S.first_field M),(S.second_field M),(S.second_field N); repeat split; congruence.
  - left; destruct H as [D [t [x [-> HS]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
  - right; left; destruct H as [d [e [z [-> [-> HC]]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
  - right; right; left; destruct H as [d [e [z [-> [-> HC]]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
  - right; right; right; left; destruct H as [d [e [z [-> [-> HC]]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
  - right; right; right; right; left; destruct H as [d [e [z [-> [-> HC]]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
  - right; right; right; right; right; left; destruct H as [d [e [z [-> [-> HC]]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
  - right; right; right; right; right; right; destruct H as [d [e [z [-> [-> HC]]]]].
    autorewrite with arithmetic_fields; repeat split; auto.
Qed.
Lemma eq_rule_view n M N xs : EqRule n M N (A.list_code xs) <-> EqPremises n M N xs.
Proof. unfold EqRule, EqPremises; setoid_rewrite S.member_code; reflexivity. Qed.

Lemma field3_list tag a b c xs : field3 (A.list_code (tag::a::b::c::xs))=c.
Proof. unfold field3; cbn [A.list_code]; rewrite !A.tail_cons,A.head_cons; reflexivity. Qed.
Lemma field4_list tag a b c d xs : field4 (A.list_code (tag::a::b::c::d::xs))=d.
Proof. unfold field4; cbn [A.list_code]; rewrite !A.tail_cons,A.head_cons; reflexivity. Qed.
Lemma record_fields tag n M N :
  S.first_field (A.list_code [tag;n;0;M;N])=n /\
  field3 (A.list_code [tag;n;0;M;N])=M /\
  field4 (A.list_code [tag;n;0;M;N])=N.
Proof. rewrite S.first_field_list,field3_list,field4_list; auto. Qed.
Definition Meaning j :=
  (exists n M N, j=RedRecord n M N /\ Red n M N) \/
  (exists n M N, j=EqRecord n M N /\ Equal n M N).
Lemma meaning_red n M N : Meaning (RedRecord n M N) -> Red n M N.
Proof.
  intros [[a [b [c [E H]]]]|[a [b [c [E H]]]]];
    unfold RedRecord,EqRecord in E; apply A.list_code_injective in E; inversion E; subst; assumption.
Qed.
Lemma meaning_equal n M N : Meaning (EqRecord n M N) -> Equal n M N.
Proof.
  intros [[a [b [c [E H]]]]|[a [b [c [E H]]]]];
    unfold RedRecord,EqRecord in E; apply A.list_code_injective in E; inversion E; subst; assumption.
Qed.
Lemma red_premises_sound n M N xs : Endpoints n M N ->
  (forall a b c, In (RedRecord a b c) xs -> Red a b c) ->
  RedPremises n M N xs -> Red n M N.
Proof.
  intros HS HP [H|[H|[H|[H|[H|[H|H]]]]]].
  - destruct H as [d [t [x [-> H]]]]; apply red_beta; assumption.
  - destruct H as [d [e [z [-> [-> H]]]]]; apply red_pi_left; [exact HS | apply HP,H].
  - destruct H as [d [e [z [-> [-> H]]]]]; apply red_pi_right; [exact HS | apply HP,H].
  - destruct H as [d [e [z [-> [-> H]]]]]; apply red_lam_left; [exact HS | apply HP,H].
  - destruct H as [d [e [z [-> [-> H]]]]]; apply red_lam_right; [exact HS | apply HP,H].
  - destruct H as [d [e [z [-> [-> H]]]]]; apply red_app_left; [exact HS | apply HP,H].
  - destruct H as [d [e [z [-> [-> H]]]]]; apply red_app_right; [exact HS | apply HP,H].
Qed.
Lemma eq_premises_sound n M N xs : Endpoints n M N ->
  (forall a b c, In (RedRecord a b c) xs -> Red a b c) ->
  (forall a b c, In (EqRecord a b c) xs -> Equal a b c) ->
  EqPremises n M N xs -> Equal n M N.
Proof.
  intros HS HR HE [H|[H|[H|[K [H1 H2]]]]].
  - subst; apply equal_refl; exact (proj1 HS).
  - apply equal_step,HR,H.
  - apply equal_sym,HE,H.
  - apply equal_trans with (K:=K); apply HE; assumption.
Qed.
Lemma rule_meaning j xs : Forall Meaning xs -> ConversionListRule j xs -> Meaning j.
Proof.
  intros HP [HS [[HJ HR]|[HJ HE]]]; rewrite Forall_forall in HP.
  - left; exists (S.first_field j),(field3 j),(field4 j); split; [exact HJ |].
    eapply red_premises_sound; [exact HS | | exact (proj1 (red_rule_view _ _ _ xs) HR)].
    intros a b c H; apply meaning_red,HP,H.
  - right; exists (S.first_field j),(field3 j),(field4 j); split; [exact HJ |].
    eapply eq_premises_sound; [exact HS | | | exact (proj1 (eq_rule_view _ _ _ xs) HE)].
    + intros a b c H; apply meaning_red,HP,H.
    + intros a b c H; apply meaning_equal,HP,H.
Qed.
Theorem red_trace_sound n M N : ReducesAt n M N -> Red n M N.
Proof.
  unfold ReducesAt; rewrite A.numerical_derives_exact; intro H.
  apply meaning_red; exact (A.derives_invariant ConversionListRule Meaning rule_meaning _ H).
Qed.
Theorem equal_trace_sound n M N : EquivalentAt n M N -> Equal n M N.
Proof.
  unfold EquivalentAt; rewrite A.numerical_derives_exact; intro H.
  apply meaning_equal; exact (A.derives_invariant ConversionListRule Meaning rule_meaning _ H).
Qed.
Theorem equivalent_scoped n M N : EquivalentAt n M N -> S.Scoped n M /\ S.Scoped n N.
Proof. intro H; apply equal_endpoints, equal_trace_sound,H. Qed.

Lemma red_premises_monotone n M N xs ys : incl xs ys -> RedPremises n M N xs -> RedPremises n M N ys.
Proof.
  intros HI [H|[H|[H|[H|[H|[H|H]]]]]].
  - now left.
  - right; left; destruct H as [d [e [z [HM [HN HC]]]]]; exists d,e,z; repeat split; auto.
  - right; right; left; destruct H as [d [e [z [HM [HN HC]]]]]; exists d,e,z; repeat split; auto.
  - right; right; right; left; destruct H as [d [e [z [HM [HN HC]]]]]; exists d,e,z; repeat split; auto.
  - right; right; right; right; left; destruct H as [d [e [z [HM [HN HC]]]]]; exists d,e,z; repeat split; auto.
  - right; right; right; right; right; left; destruct H as [d [e [z [HM [HN HC]]]]]; exists d,e,z; repeat split; auto.
  - right; right; right; right; right; right; destruct H as [d [e [z [HM [HN HC]]]]]; exists d,e,z; repeat split; auto.
Qed.
Lemma eq_premises_monotone n M N xs ys : incl xs ys -> EqPremises n M N xs -> EqPremises n M N ys.
Proof.
  intros HI [H|[H|[H|[K [H1 H2]]]]].
  - now left.
  - right; left; apply HI,H.
  - right; right; left; apply HI,H.
  - right; right; right; exists K; split; apply HI; assumption.
Qed.
Lemma conversion_monotone j xs ys : incl xs ys -> ConversionListRule j xs -> ConversionListRule j ys.
Proof.
  intros HI [HS [[HJ HR]|[HJ HE]]]; split; [exact HS | | exact HS |].
  - left; split; [exact HJ |].
    apply (proj2 (red_rule_view _ _ _ ys)).
    eapply red_premises_monotone; [exact HI | exact (proj1 (red_rule_view _ _ _ xs) HR)].
  - right; split; [exact HJ |].
    apply (proj2 (eq_rule_view _ _ _ ys)).
    eapply eq_premises_monotone; [exact HI | exact (proj1 (eq_rule_view _ _ _ xs) HE)].
Qed.
Lemma red_record_rule n M N xs : Endpoints n M N -> RedPremises n M N xs ->
  ConversionListRule (RedRecord n M N) xs.
Proof.
  intros HS HR; unfold ConversionListRule,ConversionRule; unfold RedRecord;
    rewrite S.first_field_list,field3_list,field4_list; split; [exact HS |].
  left; split; [reflexivity | exact (proj2 (red_rule_view _ _ _ xs) HR)].
Qed.
Lemma eq_record_rule n M N xs : Endpoints n M N -> EqPremises n M N xs ->
  ConversionListRule (EqRecord n M N) xs.
Proof.
  intros HS HE; unfold ConversionListRule,ConversionRule; unfold EqRecord;
    rewrite S.first_field_list,field3_list,field4_list; split; [exact HS |].
  right; split; [reflexivity | exact (proj2 (eq_rule_view _ _ _ xs) HE)].
Qed.
Theorem red_trace_complete n M N : Red n M N -> A.derives ConversionListRule (RedRecord n M N).
Proof.
  intro H; induction H.
  - eapply A.derives_rule with (ps:=[]); [exact conversion_monotone | | constructor].
    apply red_record_rule; [exact H | left; exists D,t,x; auto].
  - eapply A.derives_rule with (ps:=[RedRecord (n) d d1]); [exact conversion_monotone | |].
    + apply red_record_rule; [exact H | right; left; exists d,e,d1; repeat split; cbn; auto].
    + constructor; [exact IHRed | constructor].
  - eapply A.derives_rule with (ps:=[RedRecord (S n) e e1]); [exact conversion_monotone | |].
    + apply red_record_rule; [exact H | right; right; left; exists d,e,e1; repeat split; cbn; auto].
    + constructor; [exact IHRed | constructor].
  - eapply A.derives_rule with (ps:=[RedRecord (n) d d1]); [exact conversion_monotone | |].
    + apply red_record_rule; [exact H | right; right; right; left; exists d,e,d1; repeat split; cbn; auto].
    + constructor; [exact IHRed | constructor].
  - eapply A.derives_rule with (ps:=[RedRecord (S n) e e1]); [exact conversion_monotone | |].
    + apply red_record_rule; [exact H | right; right; right; right; left; exists d,e,e1; repeat split; cbn; auto].
    + constructor; [exact IHRed | constructor].
  - eapply A.derives_rule with (ps:=[RedRecord (n) d d1]); [exact conversion_monotone | |].
    + apply red_record_rule; [exact H | right; right; right; right; right; left; exists d,e,d1; repeat split; cbn; auto].
    + constructor; [exact IHRed | constructor].
  - eapply A.derives_rule with (ps:=[RedRecord (n) e e1]); [exact conversion_monotone | |].
    + apply red_record_rule; [exact H | right; right; right; right; right; right; exists d,e,e1; repeat split; cbn; auto].
    + constructor; [exact IHRed | constructor].
Qed.
Theorem equal_trace_complete n M N : Equal n M N -> A.derives ConversionListRule (EqRecord n M N).
Proof.
  intro H; induction H.
  - eapply A.derives_rule with (ps:=[]); [exact conversion_monotone | | constructor].
    apply eq_record_rule; [split; exact H | now left].
  - eapply A.derives_rule with (ps:=[RedRecord n M N]); [exact conversion_monotone | |].
    + apply eq_record_rule; [apply red_endpoints,H | right; left; now left].
    + constructor; [apply red_trace_complete,H | constructor].
  - eapply A.derives_rule with (ps:=[EqRecord n M N]); [exact conversion_monotone | |].
    + apply eq_record_rule; [destruct (equal_endpoints _ _ _ H); split; assumption |
        right; right; left; now left].
    + constructor; [exact IHEqual | constructor].
  - eapply A.derives_rule with (ps:=[EqRecord n M K;EqRecord n K N]); [exact conversion_monotone | |].
    + apply eq_record_rule.
      * destruct (equal_endpoints _ _ _ H), (equal_endpoints _ _ _ H0); split; assumption.
      * right; right; right; exists K; split; cbn; auto.
    + constructor; [exact IHEqual1 | constructor; [exact IHEqual2 | constructor]].
Qed.
Theorem red_trace_exact n M N : ReducesAt n M N <-> Red n M N.
Proof.
  split; [apply red_trace_sound | intro H; unfold ReducesAt; rewrite A.numerical_derives_exact;
    apply red_trace_complete,H].
Qed.
Theorem equal_trace_exact n M N : EquivalentAt n M N <-> Equal n M N.
Proof.
  split; [apply equal_trace_sound | intro H; unfold EquivalentAt; rewrite A.numerical_derives_exact;
    apply equal_trace_complete,H].
Qed.
Theorem reduction_exact n (m u : Term nat n) :
  ReducesAt n (A.term_code m) (A.term_code u) <-> step nat n m u.
Proof. rewrite red_trace_exact; split; [intro H; eapply red_native; eauto | apply red_code]. Qed.
Theorem equivalent_exact n (m u : Term nat n) :
  EquivalentAt n (A.term_code m) (A.term_code u) <-> def_equiv nat n m u.
Proof. rewrite equal_trace_exact; split; [intro H; eapply equal_native; eauto | apply equal_code]. Qed.
Theorem equivalent_reconstruct n M N : EquivalentAt n M N ->
  exists (m u : Term nat n), M=A.term_code m /\ N=A.term_code u /\ def_equiv nat n m u.
Proof.
  intro H; destruct (equivalent_scoped _ _ _ H) as [HM HN].
  destruct (S.scoped_reconstruct _ _ HM) as [m EM], (S.scoped_reconstruct _ _ HN) as [u EN].
  exists m,u; repeat split; auto; apply equivalent_exact; congruence.
Qed.

End MM0ArithmeticConversion.
Print Assumptions MM0ArithmeticConversion.red_native.
Print Assumptions MM0ArithmeticConversion.equal_native.
Print Assumptions MM0ArithmeticConversion.reduction_exact.
Print Assumptions MM0ArithmeticConversion.equivalent_exact.
Print Assumptions MM0ArithmeticConversion.equivalent_reconstruct.
