(** Independent finite generation of complete source positions produces actual
    Horn proofs of their computed output.  The canonical proof branches are
    compiled from LOCAL checker graphs, not obtained from a semantic model.
    The source enumeration includes rejected and malformed raw trees.  The
    fragment budget and its tables remain external; this is not an internal
    raw parser, arbitrary-budget compiler, or consistency theorem. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.Combinatory Require Import ChurchFinite FiniteGeneratedCodes
  IndexedHornEncoding IndexedHornTransport FiniteTypeDispatch FiniteModelSoundness.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization
  FiniteCodeFragments FiniteRawDecoding CheckerHornGraph FiniteCheckerInterpretation.
Import ListNotations.

Module CheckerHornGeneration.
Import CommonCodes Core Structural.
Module C := CheckerHornGraph.CheckerHornGraph.
Module J := FiniteCheckerInterpretation.FiniteCheckerInterpretation.
Module B := FiniteCodeFragments.
Module F := FiniteGeneratedCodes.FiniteGeneratedCodes.
Module I := IndexedHornEncoding.IndexedHornEncoding.
Module T := IndexedHornTransport.IndexedHornTransport.
Module CF := ChurchFinite.ChurchFinite.
Module D := FiniteTypeDispatch.FiniteTypeDispatch.
Module R := FiniteRawDecoding.FiniteRawDecoding.
Module P := FiniteModelSoundness.FiniteModelSoundness.
Local Notation Typed := (@typ nat RankSorts _).

Definition count b := length (B.codes b).
Definition source b (i : Fin (count b)) := B.lookup (B.codes b) i.
Definition answer b (bottom : bool) i :=
  if bottom then raw_bottom_check (source b i) else raw_check (source b i).
Definition root b (bottom : bool) i :=
  if bottom then C.BottomQuery (source b i) (answer b bottom i)
  else C.RawQuery (source b i) (answer b bottom i).
Definition native_proof b bottom i : P.Proof (C.clauses b) (root b bottom i).
Proof.
  destruct bottom; cbn [root answer];
    [apply C.bottom_proof|apply C.raw_proof]; apply B.lookup_in.
Defined.
Definition query_map b bottom i := J.index b (root b bottom i).
Definition program {n} b bottom : Term nat n := T.code_map (query_map b bottom).
Definition source_type {n} b : Term nat n := I.code_type (count b).
Definition branch {n} b bottom i : Term nat n :=
  lift_closed (@J.encode 0 b (root b bottom i) (native_proof b bottom i)).
Definition motive {n} b bottom : Term nat n := lam (source_type b)
  (J.proof_type b (app (program b bottom) (var fzero))).

Theorem source_member b i : In (source b i) (B.codes b).
Proof. apply B.lookup_in. Qed.
Theorem source_type_sorted {n} (G : Ctx nat n) b : Typed G (source_type b) (𝓤 1).
Proof. apply I.code_type_sorted. Qed.
Lemma program_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@program m b bottom) = @program n b bottom.
Proof. apply T.code_map_replace. Qed.
Theorem program_typed {n} (G : Ctx nat n) b bottom :
  Typed G (program b bottom) (CF.map_type 0 (count b) (J.arity b)).
Proof. apply CF.map_typed. Qed.
Theorem program_application {n} (G : Ctx nat n) b bottom q :
  Typed G q (source_type b) -> Typed G (app (program b bottom) q) (J.code_type b).
Proof. apply T.code_map_typed. Qed.
Theorem program_beta {n} b bottom i :
  reduces_to nat n (app (program b bottom) (CF.selector 0 (count b) i))
    (J.query_code b (root b bottom i)).
Proof. apply CF.map_selector_beta. Qed.
Lemma branch_replace b bottom i m n (sigma : Fin m -> Term nat n) :
  replace sigma (@branch m b bottom i) = @branch n b bottom i.
Proof. apply replace_lift_closed. Qed.
Theorem branch_typed {n} (G : Ctx nat n) b bottom i :
  Typed G (branch b bottom i) (J.proof_type b (J.query_code b (root b bottom i))).
Proof.
  pose proof (lift_closed_typed G _ _ (J.encode_typed ε b _ (native_proof b bottom i))) as H.
  unfold lift_closed,J.proof_type,J.query_code in H;
    rewrite I.proof_type_rename,CF.selector_rename in H; exact H.
Qed.
Lemma motive_replace b bottom m n (sigma : Fin m -> Term nat n) :
  replace sigma (@motive m b bottom) = @motive n b bottom.
Proof.
  unfold motive,source_type,J.proof_type; cbn [replace].
  rewrite I.code_type_replace,I.proof_type_replace; cbn [replace].
  now rewrite program_replace.
Qed.
Theorem motive_typed {n} (G : Ctx nat n) b bottom :
  Typed G (motive b bottom) (F.predicate_type (count b) 3).
Proof.
  unfold motive,F.predicate_type,D.table_type; eapply typ_λ; [apply source_type_sorted|].
  apply J.proof_type_sorted,program_application.
  unfold source_type.
  rewrite <- (@I.code_type_rename (count b) n (S n) fsucc).
  change (Typed (G & source_type b) (var fzero) ((G & source_type b) !! fzero)); constructor.
Qed.
Theorem motive_beta {n} b bottom (q : Term nat n) :
  reduces_to nat n (app (motive b bottom) q)
    (J.proof_type b (app (program b bottom) q)).
Proof.
  unfold motive; eapply rtc_step; [apply step_beta|].
  unfold subst,J.proof_type; rewrite I.proof_type_replace; cbn [replace fin_match].
  rewrite program_replace; reflexivity.
Qed.
Lemma proof_query_reduces {n} b (q q' : Term nat n) :
  reduces_to nat n q q' -> reduces_to nat n (J.proof_type b q) (J.proof_type b q').
Proof.
  intro HQ; unfold J.proof_type,I.proof_type.
  apply (@Π_cong_r nat (reduces_to nat) _).
  unfold I.body; apply D.matrix_reduces; intro i.
  dependent elimination i as [fzero|fsucc j]; cbn [I.atom_env fin_match].
  - apply (@app_cong_r nat (reduces_to nat) _),rename_rtc,HQ.
  - reflexivity.
Qed.
Theorem canonical_motive_beta {n} b bottom i :
  reduces_to nat n (app (motive b bottom) (CF.selector 0 (count b) i))
    (J.proof_type b (J.query_code b (root b bottom i))).
Proof. eapply rtc_trans; [apply motive_beta|apply proof_query_reduces,program_beta]. Qed.
Theorem branch_at_motive {n} (G : Ctx nat n) b bottom i :
  Typed G (branch b bottom i) (app (motive b bottom) (CF.selector 0 (count b) i)).
Proof.
  eapply typ_conv; [apply branch_typed| |symmetry; apply D.reduction_equiv,canonical_motive_beta].
  eapply F.predicate_application; [apply motive_typed|apply CF.selector_typed].
Qed.

Definition produce {n} b bottom : Term nat n :=
  F.uniform_eliminator (count b) 3 (motive b bottom) (branch b bottom).
Definition producer_type {n} b bottom : Term nat n :=
  F.uniform_type (count b) 3 (motive b bottom).
Theorem producer_typed {n} (G : Ctx nat n) b bottom :
  Typed G (produce b bottom) (producer_type b bottom).
Proof. apply F.uniform_eliminator_typed; [apply motive_typed|apply branch_at_motive]. Qed.
Theorem producer_type_sorted {n} (G : Ctx nat n) b bottom :
  Typed G (producer_type b bottom) (𝓤 (F.elimination_rank (count b) 3)).
Proof. apply F.uniform_type_sorted,motive_typed. Qed.
Theorem producer_rank_bound b : F.elimination_rank (count b) 3 <= 5.
Proof. apply F.elimination_rank_bound. Qed.
Theorem arbitrary_generated_proof {n} (G : Ctx nat n) b bottom q e :
  Typed G q (source_type b) -> Typed G e (F.generated (count b) 3 q) ->
  Typed G (app (app (produce b bottom) q) e)
    (J.proof_type b (app (program b bottom) q)).
Proof.
  intros HQ HE; eapply typ_conv.
  - apply F.arbitrary_generated_sound; [apply motive_typed|apply branch_at_motive|exact HQ|exact HE].
  - apply J.proof_type_sorted,program_application,HQ.
  - apply D.reduction_equiv,motive_beta.
Qed.
Theorem arbitrary_generated_sound {n} (G : Ctx nat n) b bottom q e :
  Typed G q (source_type b) -> Typed G e (F.generated (count b) 3 q) ->
  Typed G
    (app (app (J.reflect b) (app (program b bottom) q)) (app (app (produce b bottom) q) e))
    (app (J.truth_predicate b) (app (program b bottom) q)).
Proof.
  intros HQ HE; apply J.arbitrary_query_sound;
    [apply program_application,HQ|apply arbitrary_generated_proof; assumption].
Qed.

(** A canonical generation witness computes to the compiled local Horn tree.
    This is a statement about the explicit elimination body, not an eta law. *)
Theorem canonical_elimination_beta {n} b bottom i :
  reduces_to nat n
    (F.eliminate (count b) 3 (motive b bottom) (branch b bottom)
      (CF.selector 0 (count b) i) (F.point (count b) 3 i)) (branch b bottom i).
Proof. apply R.generated_point_beta. Qed.

Lemma eliminate_replace k r m n (sigma : Fin m -> Term nat n) P branches q e :
  replace sigma (F.eliminate k r P branches q e) =
  F.eliminate k r (replace sigma P) (fun i => replace sigma (branches i))
    (replace sigma q) (replace sigma e).
Proof. unfold F.eliminate; rewrite R.supply_replace; reflexivity. Qed.
Theorem produce_beta {n} b bottom (q e : Term nat n) :
  reduces_to nat n (app (app (produce b bottom) q) e)
    (F.eliminate (count b) 3 (motive b bottom) (branch b bottom) q e).
Proof.
  unfold produce,F.uniform_eliminator,F.eliminator_at.
  eapply rtc_trans; [apply (@app_cong_l nat (reduces_to nat) _),rtc_in,step_beta|].
  unfold subst; cbn [replace]; rewrite F.generated_replace,eliminate_replace.
  cbn [replace transpose fin_match].
  eapply rtc_step; [apply step_beta|].
  unfold subst; rewrite eliminate_replace; cbn [replace fin_match].
  unfold shift; rewrite !replace_rename.
  rewrite !motive_replace.
  unfold F.eliminate.
  erewrite R.supply_ext; [reflexivity|intro i; rewrite !replace_rename,!branch_replace; reflexivity].
Qed.
Theorem canonical_produce_beta {n} b bottom i :
  reduces_to nat n
    (app (app (produce b bottom) (CF.selector 0 (count b) i)) (F.point (count b) 3 i))
    (branch b bottom i).
Proof. eapply rtc_trans; [apply produce_beta|apply canonical_elimination_beta]. Qed.

Theorem source_roundtrip b q i : B.fragment_index b q = Some i -> source b i = q.
Proof. apply B.fragment_index_roundtrip. Qed.
Theorem query_map_source_injective b bottom i j :
  query_map b bottom i = query_map b bottom j -> source b i = source b j.
Proof.
  intro H; assert (root b bottom i = root b bottom j) as E.
  { apply (J.index_injective b); [exact (J.proof_supported b _ (native_proof b bottom i))|
      exact (J.proof_supported b _ (native_proof b bottom j))|exact H]. }
  destruct bottom; cbn [root] in E; now injection E.
Qed.
Theorem all_raw_sources_covered b q : code_size q <= b -> exists i,
  B.fragment_index b q = Some i /\ source b i = q /\
  Typed ε (CF.selector 0 (count b) i) (source_type b) /\
  Typed ε (F.point (count b) 3 i) (F.generated (count b) 3 (CF.selector 0 (count b) i)).
Proof.
  intro HQ; destruct (B.fragment_index_complete b q HQ) as [i HI].
  exists i; split; [exact HI|]; split; [now apply source_roundtrip|].
  split; [apply CF.selector_typed|apply F.point_typed].
Qed.
Theorem canonical_produce_typed {n} (G : Ctx nat n) b bottom i :
  Typed G
    (app (app (produce b bottom) (CF.selector 0 (count b) i)) (F.point (count b) 3 i))
    (J.proof_type b (J.query_code b (root b bottom i))).
Proof.
  eapply typ_conv.
  - apply arbitrary_generated_proof; [apply CF.selector_typed|apply F.point_typed].
  - apply J.proof_type_sorted,J.query_code_typed.
  - apply D.reduction_equiv,proof_query_reduces,program_beta.
Qed.

End CheckerHornGeneration.
