From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq.
From PTSrk.Combinatory Require Import MM0NativeSyntax MM0ArithmeticSyntax
  MM0ArithmeticScope MM0ArithmeticOperations MM0ArithmeticOperationTraces MM0ArithmeticOperationGuards
  MM0ArithmeticLookup MM0ArithmeticConversion.
Import ListNotations.

(** Standard-natural interpretation of the ORIGINAL six-rule typing graph.
    The public predicate below is a literal finite numerical trace; the
    independent constructor view is only an intermediate proof device. *)
Module MM0ArithmeticTyping.
Module A := MM0ArithmeticSyntax.MM0ArithmeticSyntax.
Module Q := MM0NativeSyntax.MM0NativeSyntax.
Module S := MM0ArithmeticScope.MM0ArithmeticScope.
Module O := MM0ArithmeticOperations.MM0ArithmeticOperations.
Module OG := MM0ArithmeticOperationGuards.MM0ArithmeticOperationGuards.
Module L := MM0ArithmeticLookup.MM0ArithmeticLookup.

Definition Scoped G M T := S.Context G /\
  S.Scoped (length (A.list_decode G)) M /\ S.Scoped (length (A.list_decode G)) T.
Lemma native_scoped n (G : Ctx nat n) (m t : Term nat n) :
  Scoped (A.context_code G) (A.term_code m) (A.term_code t).
Proof. split; [apply S.context_code_scoped | rewrite S.context_code_decode;
  split; apply S.scoped_code]. Qed.

Inductive Typed : nat -> nat -> nat -> Prop :=
| typed_universe G i : Scoped G (A.universe i) (A.universe 0) ->
    Typed G (A.universe i) (A.universe 0)
| typed_variable G i T : Scoped G (A.variable i) T -> L.Lookup G i T ->
    Typed G (A.variable i) T
| typed_product G D E a b : Scoped G (A.product D E) (A.universe (Nat.max (S a) b)) ->
    Typed G D (A.universe a) -> Typed (A.cons D G) E (A.universe b) ->
    Typed G (A.product D E) (A.universe (Nat.max (S a) b))
| typed_abstraction G D t B a : Scoped G (A.abstraction D t) (A.product D B) ->
    Typed G D (A.universe a) -> Typed (A.cons D G) t B ->
    Typed G (A.abstraction D t) (A.product D B)
| typed_application G f x D B T : Scoped G (A.application f x) T ->
    Typed G f (A.product D B) -> Typed G x D -> O.Substituted 0 x B T ->
    Typed G (A.application f x) T
| typed_conversion G M T B a : Scoped G M T -> Typed G M B ->
    Typed G T (A.universe a) -> MM0ArithmeticConversion.MM0ArithmeticConversion.EquivalentAt (length (A.list_decode G)) B T ->
    Typed G M T.
Lemma typed_scoped G M T : Typed G M T -> Scoped G M T.
Proof. intro H; destruct H; assumption. Qed.
Lemma typed_terms n (G : Ctx nat n) M T : Typed (A.context_code G) M T ->
  exists m t : Term nat n, M=A.term_code m /\ T=A.term_code t.
Proof.
  intro H; apply typed_scoped in H; unfold Scoped in H;
  rewrite S.context_code_decode in H; destruct H as [_ [HM HT]].
  apply S.scoped_exact in HM as [m HM]; apply S.scoped_exact in HT as [t HT];
    exists m,t; auto.
Qed.
Theorem quote_typing n (G : Ctx nat n) (m t : Term nat n) :
  @typ nat RankSorts n G m t -> Typed (A.context_code G) (A.term_code m) (A.term_code t).
Proof.
  intro H; induction H.
  - change (ℓ'=0) in H; subst; cbn [A.term_code]; apply typed_universe;
      exact (native_scoped n Γ (𝓤 ℓ) (𝓤 0)).
  - change (ℓ=Nat.max (S ℓₜ) ℓᵤ) in H1; subst; apply typed_product; auto;
      exact (native_scoped n Γ (Π T U) (𝓤 (Nat.max (S ℓₜ) ℓᵤ))).
  - apply typed_variable; [exact (native_scoped n Γ (var i) (Context.index Γ i)) | apply L.lookup_code].
  - eapply typed_abstraction; eauto; exact (native_scoped n Γ (lam U t) (Π U T)).
  - eapply typed_application with (D:=A.term_code U) (B:=A.term_code T).
    + exact (native_scoped n Γ (app t u) (subst T u)).
    + exact IHtyp1.
    + exact IHtyp2.
    + apply O.original_substitution_exact; reflexivity.
  - eapply typed_conversion; eauto using native_scoped.
    rewrite S.context_code_decode; apply MM0ArithmeticConversion.MM0ArithmeticConversion.equivalent_exact; assumption.
Qed.

Theorem typing_reconstruct G M T (H : Typed G M T) :
  forall n (G0 : Ctx nat n) (m t : Term nat n),
    G=A.context_code G0 -> M=A.term_code m -> T=A.term_code t ->
    @typ nat RankSorts n G0 m t.
Proof.
  induction H; intros n G0 m u EG EM ET; subst G.
  - assert (m=𝓤 i) by (apply A.term_code_injective; symmetry; exact EM).
    assert (u=𝓤 0) by (apply A.term_code_injective; symmetry; exact ET).
    subst; constructor; reflexivity.
  - destruct (L.lookup_code_reconstruct _ G0 _ _ H0) as [i0 [Ei EA]].
    assert (m=var i0) by (apply A.term_code_injective; cbn; rewrite <- Ei; symmetry; exact EM).
    assert (u=Context.index G0 i0) by (apply A.term_code_injective; congruence).
    subst; constructor.
  - destruct (MM0ArithmeticConversion.MM0ArithmeticConversion.code_pi_inv n m D E EM) as [d [e [-> [ED EE]]]].
    assert (u=𝓤 (Nat.max (S a) b)) by (apply A.term_code_injective; symmetry; exact ET).
    subst u; eapply typ_Π with (ℓₜ:=a) (ℓᵤ:=b);
      [eapply IHTyped1 | eapply IHTyped2 | reflexivity]; cbn; congruence.
  - destruct (MM0ArithmeticConversion.MM0ArithmeticConversion.code_lam_inv n m D t EM) as [d [v [-> [ED EV]]]].
    destruct (MM0ArithmeticConversion.MM0ArithmeticConversion.code_pi_inv n u D B ET) as [d' [b [-> [ED' EB]]]].
    assert (d'=d) by (apply A.term_code_injective; congruence); subst d'.
    eapply typ_λ with (ℓ:=a); [eapply IHTyped1 | eapply IHTyped2]; cbn; congruence.
  - destruct (MM0ArithmeticConversion.MM0ArithmeticConversion.code_app_inv n m f x EM) as [ff [xx [-> [EF EX]]]].
    destruct (typed_terms _ G0 f (A.product D B) H0) as [f' [p [Ef' Ep]]].
    destruct (MM0ArithmeticConversion.MM0ArithmeticConversion.code_pi_inv n p D B Ep) as [d [b [-> [ED EB]]]].
    assert (E : O.Substituted 0 (A.term_code xx) (A.term_code b) T) by congruence.
    apply O.original_substitution_exact in E.
    assert (u=subst b xx) by (apply A.term_code_injective; congruence).
    subst u; eapply typ_app with (U:=d); [eapply IHTyped1 | eapply IHTyped2]; cbn; congruence.
  - destruct (typed_terms _ G0 M B H0) as [m' [t' [Em' Et']]].
    eapply typ_conv with (T:=t') (ℓ:=a).
    + eapply IHTyped1; eauto.
    + eapply IHTyped2; eauto; reflexivity.
    + apply MM0ArithmeticConversion.MM0ArithmeticConversion.equivalent_exact; rewrite S.context_code_decode in H2; congruence.
Qed.
Theorem tree_typing_exact n (G : Ctx nat n) (m t : Term nat n) :
  Typed (A.context_code G) (A.term_code m) (A.term_code t) <->
  @typ nat RankSorts n G m t.
Proof. split; [intro H; eapply typing_reconstruct; eauto | apply quote_typing]. Qed.

Definition judgment G M T := A.pair G (A.pair M T).
Definition context_of j := A.first j.
Definition subject_of j := A.first (A.second j).
Definition type_of j := A.second (A.second j).
Definition member j l := In j (A.list_decode l).

(** This is the literal projection-guard formula of PTSOriginal.mm1. *)
Definition UniverseRule M T := M=A.universe (S.first_field M) /\ T=A.universe 0.
Definition VariableRule G M T := M=A.variable (S.first_field M) /\ L.Lookup G (S.first_field M) T.
Definition ProductRule G M T l :=
  M=A.product (S.first_field M) (S.second_field M) /\
  exists a b, T=A.universe (Nat.max (S a) b) /\
    member (judgment G (S.first_field M) (A.universe a)) l /\
    member (judgment (A.cons (S.first_field M) G) (S.second_field M) (A.universe b)) l.
Definition AbstractionRule G M T l :=
  M=A.abstraction (S.first_field M) (S.second_field M) /\
  T=A.product (S.first_field T) (S.second_field T) /\ S.first_field M=S.first_field T /\
  exists a, member (judgment G (S.first_field M) (A.universe a)) l /\
    member (judgment (A.cons (S.first_field M) G) (S.second_field M) (S.second_field T)) l.
Definition ApplicationRule G M T l :=
  M=A.application (S.first_field M) (S.second_field M) /\
  exists D B, member (judgment G (S.first_field M) (A.product D B)) l /\
    member (judgment G (S.second_field M) D) l /\
    OG.Substituted 0 (S.second_field M) B T.
Definition ConversionRule G M T l := exists B a,
  member (judgment G M B) l /\ member (judgment G T (A.universe a)) l /\
    MM0ArithmeticConversion.MM0ArithmeticConversion.EquivalentAt (length (A.list_decode G)) B T.
Definition OriginalRules G M T l := UniverseRule M T \/ (VariableRule G M T \/
  (ProductRule G M T l \/ (AbstractionRule G M T l \/
   (ApplicationRule G M T l \/ ConversionRule G M T l)))).
Definition OriginalRule G M T l := Scoped G M T /\ OriginalRules G M T l.
Definition OriginalSteps j l := OriginalRule (context_of j) (subject_of j) (type_of j) l.
Definition OriginalTyped G M T := A.numerical_derives OriginalSteps (judgment G M T).
Definition ListSteps j xs := OriginalSteps j (A.list_code xs).

Lemma judgment_fields G M T : context_of (judgment G M T)=G /\
  subject_of (judgment G M T)=M /\ type_of (judgment G M T)=T.
Proof. unfold context_of,subject_of,type_of,judgment;
  rewrite A.first_pair,A.second_pair,A.first_pair,A.second_pair; auto. Qed.
Lemma judgment_rule G M T xs : ListSteps (judgment G M T) xs <->
  OriginalRule G M T (A.list_code xs).
Proof. unfold ListSteps,OriginalSteps,context_of,subject_of,type_of,judgment;
  now rewrite A.first_pair,A.second_pair,A.first_pair,A.second_pair. Qed.
Lemma member_code j xs : member j (A.list_code xs) <-> In j xs.
Proof. unfold member; now rewrite A.list_decode_code. Qed.


Definition NormalRule G M T xs := Scoped G M T /\
 ((exists i, M=A.universe i /\ T=A.universe 0) \/
  (exists i, M=A.variable i /\ L.Lookup G i T) \/
  (exists D E a b, M=A.product D E /\ T=A.universe (Nat.max (S a) b) /\
    In (judgment G D (A.universe a)) xs /\ In (judgment (A.cons D G) E (A.universe b)) xs) \/
  (exists D t B a, M=A.abstraction D t /\ T=A.product D B /\
    In (judgment G D (A.universe a)) xs /\ In (judgment (A.cons D G) t B) xs) \/
  (exists f x D B, M=A.application f x /\
    In (judgment G f (A.product D B)) xs /\ In (judgment G x D) xs /\ O.Substituted 0 x B T) \/
  (exists B a, In (judgment G M B) xs /\ In (judgment G T (A.universe a)) xs /\
    MM0ArithmeticConversion.MM0ArithmeticConversion.EquivalentAt (length (A.list_decode G)) B T)).
Definition NormalSteps j xs := NormalRule (context_of j) (subject_of j) (type_of j) xs.
Lemma normal_judgment G M T xs : NormalSteps (judgment G M T) xs <-> NormalRule G M T xs.
Proof. unfold NormalSteps,context_of,subject_of,type_of,judgment;
  now rewrite A.first_pair,A.second_pair,A.first_pair,A.second_pair. Qed.

Local Ltac fields :=
  unfold A.universe,A.variable,A.product,A.abstraction,A.application in *;
  rewrite ?S.first_field_list,?S.second_field_list in *.
Lemma literal_normal G M T xs : OriginalRule G M T (A.list_code xs) <-> NormalRule G M T xs.
Proof.
  unfold OriginalRule,OriginalRules,NormalRule;
  split; intros [HS HR]; split; [exact HS | | exact HS |].
  - destruct HR as [H | [H | [H | [H | [H | H]]]]].
    + left; unfold UniverseRule in H; exists (S.first_field M); exact H.
    + right; left; unfold VariableRule in H; exists (S.first_field M); exact H.
    + right; right; left; destruct H as [HM [a [b [HT [HD HE]]]]].
      exists (S.first_field M),(S.second_field M),a,b;
        repeat split; auto; apply member_code; assumption.
    + right; right; right; left; destruct H as [HM [HT [HD [a [HA HB]]]]].
      exists (S.first_field M),(S.second_field M),(S.second_field T),a;
        repeat split; auto; try (apply member_code; assumption).
      congruence.
    + right; right; right; right; left; destruct H as [HM [D [B [HF [HX HB]]]]].
      exists (S.first_field M),(S.second_field M),D,B;
        repeat split; auto; try (apply member_code; assumption).
      apply OG.sub_exact; exact HB.
    + right; right; right; right; right; destruct H as [B [a [HM [HA HB]]]].
      exists B,a; repeat split; auto; apply member_code; assumption.
  - destruct HR as [H | [H | [H | [H | [H | H]]]]].
    + left; destruct H as [i [-> ->]]; unfold UniverseRule; fields; auto.
    + right; left; destruct H as [i [-> HL]]; unfold VariableRule; fields; auto.
    + right; right; left; destruct H as [D [E [a [b [-> [-> [HD HE]]]]]]].
      unfold ProductRule; fields; split; [reflexivity |]; exists a,b;
        repeat split; auto; apply member_code; assumption.
    + right; right; right; left; destruct H as [D [t [B [a [-> [-> [HD Ht]]]]]]].
      unfold AbstractionRule; fields; repeat split; try reflexivity;
        exists a; split; apply member_code; assumption.
    + right; right; right; right; left; destruct H as [f [x [D [B [-> [HF [HX HB]]]]]]].
      unfold ApplicationRule; fields; split; [reflexivity |]; exists D,B;
        repeat split; try (apply member_code; assumption).
      apply OG.sub_exact; exact HB.
    + right; right; right; right; right; destruct H as [B [a [HM [HA HB]]]].
      unfold ConversionRule; exists B,a; repeat split; auto; apply member_code; assumption.
Qed.
Lemma list_steps_normal j xs : ListSteps j xs <-> NormalSteps j xs.
Proof. apply literal_normal. Qed.
Lemma normal_monotone j xs ys : incl xs ys -> NormalSteps j xs -> NormalSteps j ys.
Proof.
  unfold NormalSteps,NormalRule; intros HI [HS HR]; split; auto.
  destruct HR as [H | [H | [H | [H | [H | H]]]]].
  - now left.
  - right; now left.
  - right; right; left; destruct H as [D [E [a [b [HM [HT [HD HE]]]]]]].
    exists D,E,a,b; repeat split; auto.
  - right; right; right; left; destruct H as [D [t [B [a [HM [HT [HD Ht]]]]]]].
    exists D,t,B,a; repeat split; auto.
  - right; right; right; right; left; destruct H as [f [x [D [B [HM [HF [HX HB]]]]]]].
    exists f,x,D,B; repeat split; auto.
  - right; right; right; right; right; destruct H as [B [a [HM [HA HB]]]].
    exists B,a; repeat split; auto.
Qed.
Definition Meaning j := Typed (context_of j) (subject_of j) (type_of j).
Lemma meaning_judgment G M T : Meaning (judgment G M T) <-> Typed G M T.
Proof. unfold Meaning,context_of,subject_of,type_of,judgment;
  now rewrite A.first_pair,A.second_pair,A.first_pair,A.second_pair. Qed.
Lemma normal_sound j xs : Forall Meaning xs -> NormalSteps j xs -> Meaning j.
Proof.
  intros HP [HS HR]; rewrite Forall_forall in HP; unfold Meaning.
  destruct HR as [H | [H | [H | [H | [H | H]]]]].
  - destruct H as [i [HM HT]]; rewrite HM,HT in HS |- *; apply typed_universe; exact HS.
  - destruct H as [i [HM HL]]; rewrite HM in HS |- *; apply typed_variable; assumption.
  - destruct H as [D [E [a [b [HM [HT [HD HE]]]]]]].
    rewrite HM,HT in HS |- *; apply typed_product; auto;
      [apply meaning_judgment, (HP _ HD) | apply meaning_judgment, (HP _ HE)].
  - destruct H as [D [t [B [a [HM [HT [HD Ht]]]]]]].
    rewrite HM,HT in HS |- *; eapply typed_abstraction; eauto;
      [apply meaning_judgment, (HP _ HD) | apply meaning_judgment, (HP _ Ht)].
  - destruct H as [f [x [D [B [HM [HF [HX HB]]]]]]].
    rewrite HM in HS |- *; eapply typed_application; eauto;
      [apply meaning_judgment, (HP _ HF) | apply meaning_judgment, (HP _ HX)].
  - destruct H as [B [a [HM [HA HB]]]].
    eapply typed_conversion; eauto;
      [apply meaning_judgment, (HP _ HM) | apply meaning_judgment, (HP _ HA)].
Qed.
Lemma tree_normal_complete G M T : Typed G M T -> A.derives NormalSteps (judgment G M T).
Proof.
  intro H; induction H.
  - apply (A.derives_rule NormalSteps normal_monotone _ []); [|constructor].
    apply normal_judgment; split; auto; left; exists i; auto.
  - apply (A.derives_rule NormalSteps normal_monotone _ []); [|constructor].
    apply normal_judgment; split; auto; right; left; exists i; auto.
  - apply (A.derives_rule NormalSteps normal_monotone _
      [judgment G D (A.universe a);judgment (A.cons D G) E (A.universe b)]);
      [|repeat constructor; assumption].
    apply normal_judgment; split; auto; right; right; left; exists D,E,a,b;
      repeat split; cbn; auto.
  - apply (A.derives_rule NormalSteps normal_monotone _
      [judgment G D (A.universe a);judgment (A.cons D G) t B]);
      [|repeat constructor; assumption].
    apply normal_judgment; split; auto; right; right; right; left; exists D,t,B,a;
      repeat split; cbn; auto.
  - apply (A.derives_rule NormalSteps normal_monotone _
      [judgment G f (A.product D B);judgment G x D]);
      [|repeat constructor; assumption].
    apply normal_judgment; split; auto; right; right; right; right; left; exists f,x,D,B;
      repeat split; cbn; auto.
  - apply (A.derives_rule NormalSteps normal_monotone _
      [judgment G M B;judgment G T (A.universe a)]);
      [|repeat constructor; assumption].
    apply normal_judgment; split; auto; right; right; right; right; right; exists B,a;
      repeat split; cbn; auto.
Qed.
Lemma traces_normal xs : A.trace ListSteps xs <-> A.trace NormalSteps xs.
Proof. induction xs; cbn [A.trace]; [tauto | rewrite list_steps_normal,IHxs; tauto]. Qed.
Theorem arithmetic_tree_exact G M T : OriginalTyped G M T <-> Typed G M T.
Proof.
  unfold OriginalTyped; rewrite A.numerical_derives_exact; change
    (A.derives ListSteps (judgment G M T) <-> Typed G M T).
  split.
  - intros [xs [HT HM]]; apply meaning_judgment.
    apply (A.derives_invariant NormalSteps Meaning normal_sound).
    exists xs; split; auto; apply traces_normal; exact HT.
  - intro H; destruct (tree_normal_complete _ _ _ H) as [xs [HT HM]].
    exists xs; split; auto; apply traces_normal; exact HT.
Qed.
Theorem original_typing_exact n (G : Ctx nat n) (m t : Term nat n) :
  OriginalTyped (A.context_code G) (A.term_code m) (A.term_code t) <->
  @typ nat RankSorts n G m t.
Proof. rewrite arithmetic_tree_exact; apply tree_typing_exact. Qed.
Theorem original_typing_reconstruct G M T : OriginalTyped G M T ->
  exists (G0 : Ctx nat (length (A.list_decode G)))
         (m t : Term nat (length (A.list_decode G))),
    G=A.context_code G0 /\ M=A.term_code m /\ T=A.term_code t /\
    @typ nat RankSorts (length (A.list_decode G)) G0 m t.
Proof.
  rewrite arithmetic_tree_exact; intro H; pose proof (typed_scoped _ _ _ H) as [HG [HM HT]].
  apply S.context_exact in HG as [G0 HG]; apply S.scoped_exact in HM as [m HM];
    apply S.scoped_exact in HT as [t HT].
  exists G0,m,t; repeat split; auto; eapply typing_reconstruct; eauto.
Qed.

End MM0ArithmeticTyping.
Print Assumptions MM0ArithmeticTyping.tree_typing_exact.
Print Assumptions MM0ArithmeticTyping.original_typing_exact.
Print Assumptions MM0ArithmeticTyping.original_typing_reconstruct.
