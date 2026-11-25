(** The literal source-indexed checker graph has a finite interpretation in
    ORIGINAL PTS syntax. Its fixed support is chosen before the query. The
    Boolean model is proved from the graph clauses, not supplied as an
    admission or soundness hypothesis. Budgets and tables remain external.
    No Bottom emptiness or closed-proof canonicity is used below. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation Reduction AbstractRewriting Congruence.
From PTSrk.Combinatory Require Import FiniteHorn FiniteModelRealization
  FiniteModelSoundness ChurchFinite GuardedFiniteSupport
  HornProofEncoding IndexedHornEncoding IndexedHornRealization
  IndexedHornSoundness FiniteTypeDispatch.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateAdequacy CertificateSerialization
  FiniteCodeFragments FiniteSelectorSeparation CheckerComparisons CheckerHornGraph.
Import ListNotations.

Module FiniteCheckerInterpretation.
Module C := CheckerHornGraph.CheckerHornGraph.
Module NC := NativeProofCodes.NativeProofCodes.
Module F := GuardedFiniteSupport.GuardedFiniteSupport.
Module M := FiniteModelRealization.FiniteModelRealization.
Module P := FiniteModelSoundness.FiniteModelSoundness.
Module E := HornProofEncoding.HornProofEncoding.
Module I := IndexedHornEncoding.IndexedHornEncoding.
Module R := IndexedHornRealization.IndexedHornRealization.
Module S := IndexedHornSoundness.IndexedHornSoundness.
Module CF := ChurchFinite.ChurchFinite.
Module D := FiniteTypeDispatch.FiniteTypeDispatch.
Local Notation Typed := (@typ nat RankSorts _).

Definition seed := C.Eval (C.CC.Truth true) true.
Definition support b := F.support (C.clauses b) [] seed.
Definition arity b := F.cardinality (C.clauses b) [] seed.
Definition index b := F.index C.atom_eq_dec (C.clauses b) [] seed.
Definition reify b := F.reify (C.clauses b) [] seed.
Definition clauses b := F.indexed_clauses C.atom_eq_dec (C.clauses b) [] seed.
Definition truth b i := C.truth (reify b i).

Theorem index_roundtrip b a : In a (support b) -> reify b (index b a) = a.
Proof. apply F.reify_index. Qed.
Theorem index_injective b a a' :
  In a (support b) -> In a' (support b) -> index b a = index b a' -> a = a'.
Proof. apply F.index_injective. Qed.
Theorem truth_roundtrip b a : In a (support b) -> truth b (index b a) = C.truth a.
Proof. intro H; unfold truth; now rewrite index_roundtrip. Qed.
Theorem truth_model b : FiniteHorn.Model (clauses b) (fun i => truth b i = true).
Proof.
  exact (proj2 (F.reified_model_exact C.atom_eq_dec (C.clauses b) [] seed
    (fun a => C.truth a = true)) (C.graph_model b)).
Qed.

Definition code_type {n} b : Term nat n := I.code_type (arity b).
Definition query_code {n} b a : Term nat n := CF.selector 0 (arity b) (index b a).
Definition proof_type {n} b (q : Term nat n) := I.proof_type (clauses b) q.
Definition truth_predicate {n} b : Term nat n := S.truth_predicate (truth b).
Definition reflect {n} b : Term nat n := S.uniform_reflect (clauses b) (truth b).
Definition reflection_type {n} b : Term nat n := S.uniform_reflection_type (clauses b) (truth b).

Theorem code_type_sorted {n} (G : Ctx nat n) b : Typed G (code_type b) (𝓤 1).
Proof. apply I.code_type_sorted. Qed.
Theorem query_code_typed {n} (G : Ctx nat n) b a : Typed G (query_code b a) (code_type b).
Proof. apply CF.selector_typed. Qed.
Theorem query_code_injective {n} b a a' : In a (support b) -> In a' (support b) ->
  @query_code n b a = query_code b a' -> a = a'.
Proof. intros HA HB HE; apply (index_injective b); [exact HA|exact HB|].
  exact (@FiniteSelectorSeparation.selector_syntax_injective n 0 (arity b)
    (index b a) (index b a') HE). Qed.
Theorem proof_type_sorted {n} (G : Ctx nat n) b q :
  Typed G q (code_type b) -> Typed G (proof_type b q) (𝓤 3).
Proof. apply I.proof_type_sorted. Qed.
Theorem truth_predicate_typed {n} (G : Ctx nat n) b :
  Typed G (truth_predicate b) (I.predicate_type (arity b)).
Proof. apply S.truth_predicate_typed. Qed.
Theorem reflect_typed {n} (G : Ctx nat n) b :
  Typed G (reflect b) (reflection_type b).
Proof. apply S.uniform_reflect_typed,truth_model. Qed.
Theorem reflection_type_sorted {n} (G : Ctx nat n) b :
  Typed G (reflection_type b) (𝓤 4).
Proof. apply S.uniform_reflection_type_sorted. Qed.

(** Literal clause realizers are computed from the finite truth table; no
    preexisting PTS handler is an argument of this construction. *)
Definition clause_handler {n} b ps a : Term nat n :=
  M.realize_clause (map (truth b) ps) (truth b a).
Theorem clause_handler_typed {n} (G : Ctx nat n) b ps a :
  In (ps,a) (clauses b) -> Typed G (clause_handler b ps a)
    (E.rule_type ps a (fun i => app (truth_predicate b) (CF.selector 0 (arity b) i))).
Proof.
  intro H; apply S.semantic_handler_typed.
  exact (P.selected_clause_valid (clauses b) (truth b) (truth_model b) ps a H).
Qed.

Theorem arbitrary_query_sound {n} (G : Ctx nat n) b q p :
  Typed G q (code_type b) -> Typed G p (proof_type b q) ->
  Typed G (app (app (reflect b) q) p) (app (truth_predicate b) q).
Proof. intros HQ HP; apply S.arbitrary_query_sound; [apply truth_model|exact HQ|exact HP]. Qed.
Theorem canonical_query_sound {n} (G : Ctx nat n) b a p :
  In a (support b) -> Typed G p (proof_type b (query_code b a)) ->
  Typed G (app (app (reflect b) (query_code b a)) p) (M.truth_type (C.truth a)).
Proof.
  intros HA HP; pose proof (S.canonical_query_sound G (arity b) (clauses b)
    (truth b) (index b a) p (truth_model b) HP) as H.
  now rewrite truth_roundtrip in H.
Qed.
Theorem canonical_reflection_typed {n} (G : Ctx nat n) b a :
  In a (support b) -> Typed G (app (reflect b) (query_code b a))
    (Π (proof_type b (query_code b a)) (M.truth_type (C.truth a))).
Proof.
  intro HA; eapply typ_conv.
  - apply S.uniform_query_typed; [apply truth_model|apply query_code_typed].
  - eapply typ_Π; [apply proof_type_sorted,query_code_typed|apply M.truth_type_sorted|reflexivity].
  - apply D.reduction_equiv; unfold S.reflection_at_type.
    apply (@Π_cong_r nat (reduces_to nat) _); unfold query_code,shift.
    rewrite CF.selector_rename.
    rewrite <- (truth_roundtrip b a HA); apply S.truth_selector_beta.
Qed.

(** Compilation starts with an independent local Horn tree and retains its
    source-indexed query. The interpretation is not used to define this code. *)
Definition encode {n} b a (p : P.Proof (C.clauses b) a) : Term nat n :=
  R.encode (clauses b) (F.index_proof C.atom_eq_dec (C.clauses b) [] seed a p).
Theorem encode_typed {n} (G : Ctx nat n) b a (p : P.Proof (C.clauses b) a) :
  Typed G (encode b a p) (proof_type b (query_code b a)).
Proof. apply R.encode_typed. Qed.

Theorem proof_supported b a (p : P.Proof (C.clauses b) a) : In a (support b).
Proof.
  destruct p as [ps a HC children].
  exact (proj1 (F.clause_support (C.clauses b) [] seed ps a HC)).
Qed.
Definition raw_encode {n} b q (Hq : In q (codes b)) : Term nat n :=
  encode b _ (C.raw_proof b q Hq).
Definition bottom_encode {n} b q (Hq : In q (codes b)) : Term nat n :=
  encode b _ (C.bottom_proof b q Hq).
Theorem raw_encode_typed {n} (G : Ctx nat n) b q (Hq : In q (codes b)) :
  Typed G (raw_encode b q Hq)
    (proof_type b (query_code b (C.RawQuery q (raw_check q)))).
Proof. apply encode_typed. Qed.
Theorem bottom_encode_typed {n} (G : Ctx nat n) b q (Hq : In q (codes b)) :
  Typed G (bottom_encode b q Hq)
    (proof_type b (query_code b (C.BottomQuery q (raw_bottom_check q)))).
Proof. apply encode_typed. Qed.

Theorem raw_supported b q answer : In q (codes b) -> In (C.RawQuery q answer) (support b).
Proof.
  intro HQ; exact (proj1 (F.clause_support (C.clauses b) [] seed _ _
    (C.raw_bridge_present b q answer HQ))).
Qed.
Theorem bottom_supported b q answer : In q (codes b) -> In (C.BottomQuery q answer) (support b).
Proof.
  intro HQ; exact (proj1 (F.clause_support (C.clauses b) [] seed _ _
    (C.bottom_bridge_present b q answer HQ))).
Qed.
Theorem raw_source_injective {n} b q q' answer answer' :
  In q (codes b) -> In q' (codes b) ->
  @query_code n b (C.RawQuery q answer) = query_code b (C.RawQuery q' answer') ->
  q = q' /\ answer = answer'.
Proof.
  intros HQ HQ' HE; apply C.raw_query_injective.
  eapply (@query_code_injective n b); [now apply raw_supported|now apply raw_supported|exact HE].
Qed.
Theorem bottom_source_injective {n} b q q' answer answer' :
  In q (codes b) -> In q' (codes b) ->
  @query_code n b (C.BottomQuery q answer) = query_code b (C.BottomQuery q' answer') ->
  q = q' /\ answer = answer'.
Proof.
  intros HQ HQ' HE; apply C.bottom_query_injective.
  eapply (@query_code_injective n b); [now apply bottom_supported|now apply bottom_supported|exact HE].
Qed.
Theorem raw_claim_sound {n} (G : Ctx nat n) b q answer p :
  In q (codes b) -> Typed G p (proof_type b (query_code b (C.RawQuery q answer))) ->
  Typed G (app (app (reflect b) (query_code b (C.RawQuery q answer))) p)
    (M.truth_type (Bool.eqb (raw_check q) answer)).
Proof. intros HQ HP; apply canonical_query_sound; [now apply raw_supported|exact HP]. Qed.
Theorem bottom_claim_sound {n} (G : Ctx nat n) b q answer p :
  In q (codes b) -> Typed G p (proof_type b (query_code b (C.BottomQuery q answer))) ->
  Typed G (app (app (reflect b) (query_code b (C.BottomQuery q answer))) p)
    (M.truth_type (Bool.eqb (raw_bottom_check q) answer)).
Proof. intros HQ HP; apply canonical_query_sound; [now apply bottom_supported|exact HP]. Qed.

(** Every ORIGINAL derivation has a faithful complete certificate and an
    actual PTS graph proof. Only existence is extracted from the native Prop
    derivation; raw_encode/bottom_encode themselves execute on certificates.
    The Bottom direction constructs that certificate in precisely the same
    manner, without an external impossibility argument. *)
Theorem original_typing_represented {n} (G : Ctx nat n) t A :
  @wf nat RankSorts n G -> Typed G t A ->
  exists (c : NC.ContextCode n) (p : NC.Certificate n) (w : Term nat 0),
    NC.context c = G /\ NC.matches p t A /\
    Typed ε w (proof_type (code_size (encode_input c p))
      (query_code (code_size (encode_input c p)) (C.RawQuery (encode_input c p) true))).
Proof.
  intros HW HT; destruct (raw_check_complete G t A HW HT) as [c [p [HG [HM HC]]]].
  assert (HI : In (encode_input c p) (codes (code_size (encode_input c p))))
    by (apply codes_spec; reflexivity).
  exists c,p,(@raw_encode 0 _ _ HI); split; [exact HG|split; [exact HM|]].
  pose proof (raw_encode_typed ε _ _ HI) as H; now rewrite HC in H.
Qed.
Theorem original_bottom_represented t : Typed ε t NC.Bottom ->
  exists (p : NC.Certificate 0) (w : Term nat 0), NC.subject p = t /\
    Typed ε w (proof_type (code_size (encode_certificate p))
      (query_code (code_size (encode_certificate p)) (C.BottomQuery (encode_certificate p) true))).
Proof.
  intro HT; destruct (bottom_acceptance_complete t HT) as [p [HS HC]].
  assert (HI : In (encode_certificate p) (codes (code_size (encode_certificate p))))
    by (apply codes_spec; reflexivity).
  exists p,(@bottom_encode 0 _ _ HI); split; [exact HS|].
  pose proof (bottom_encode_typed ε _ _ HI) as H.
  rewrite raw_bottom_encoding,HC in H; exact H.
Qed.

Lemma code_type_replace b m n (sigma : Fin m -> Term nat n) :
  replace sigma (@code_type m b) = @code_type n b.
Proof. apply I.code_type_replace. Qed.
Lemma query_code_replace b a m n (sigma : Fin m -> Term nat n) :
  replace sigma (@query_code m b a) = @query_code n b a.
Proof. apply CF.selector_replace. Qed.
Lemma proof_type_replace b m n (sigma : Fin m -> Term nat n) q :
  replace sigma (proof_type b q) = proof_type b (replace sigma q).
Proof. apply I.proof_type_replace. Qed.
Lemma truth_predicate_replace b m n (sigma : Fin m -> Term nat n) :
  replace sigma (@truth_predicate m b) = @truth_predicate n b.
Proof. apply S.truth_predicate_replace. Qed.

Print Assumptions index_roundtrip.
Print Assumptions index_injective.
Print Assumptions truth_roundtrip.
Print Assumptions truth_model.
Print Assumptions code_type_sorted.
Print Assumptions query_code_typed.
Print Assumptions query_code_injective.
Print Assumptions proof_type_sorted.
Print Assumptions truth_predicate_typed.
Print Assumptions reflect_typed.
Print Assumptions reflection_type_sorted.
Print Assumptions clause_handler_typed.
Print Assumptions arbitrary_query_sound.
Print Assumptions canonical_query_sound.
Print Assumptions canonical_reflection_typed.
Print Assumptions encode_typed.
Print Assumptions proof_supported.
Print Assumptions raw_encode_typed.
Print Assumptions bottom_encode_typed.
Print Assumptions raw_supported.
Print Assumptions bottom_supported.
Print Assumptions raw_source_injective.
Print Assumptions bottom_source_injective.
Print Assumptions raw_claim_sound.
Print Assumptions bottom_claim_sound.
Print Assumptions original_typing_represented.
Print Assumptions original_bottom_represented.
Print Assumptions code_type_replace.
Print Assumptions query_code_replace.
Print Assumptions proof_type_replace.
Print Assumptions truth_predicate_replace.

End FiniteCheckerInterpretation.
