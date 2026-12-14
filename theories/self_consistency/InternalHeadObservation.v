(** Leftmost-head observations and independent one-layer constructor views.
    View admits every raw atom/pair without semantic or recursive premises.
    Its exact-rank-two motive permits a LOCAL atom-test refutation; neither
    source typing nor rejection is included in admission. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalCodeComparison InternalExecutionGraph
  NamedTemplates NamedBeta RepresentedCheckerClauses.
Import ListNotations.

Module InternalHeadObservation.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition C := NClosed IC.carrier.
Definition B := NClosed GT.boolean.
Definition Pair x y := napps (NClosed IC.pair) [x;y].
Definition sort_tag t := Nat.eqb (IC.tag_number t) (IC.tag_number TSort).
Definition observed_tag (negate:bool) t := if negate then negb (sort_tag t) else sort_tag t.

(** Open Bool's selector before the raw fold: Bool itself has rank one,
    whereas the raw carrier accepts a result type of EXACT rank zero. *)
Definition observer negate := close
  (nlams [(0,C);(90,NSort 0);(91,NVar 90);(92,NVar 90)]
    (napps (NVar 0) ([NVar 90] ++
      map (fun t => NVar (if observed_tag negate t then 91 else 92)) IC.tags ++
      [nlams [(201,NVar 90);(202,NVar 90)] (NVar 201)])))
  (ltac:(destruct negate; reflexivity)).
Definition head := observer false.
Definition not_head := observer true.
Definition observer_at {n} negate (x:Term nat n) := app (lift_closed (observer negate)) x.
Definition head_at {n} (x:Term nat n) := app (lift_closed head) x.
Definition not_head_at {n} (x:Term nat n) := app (lift_closed not_head) x.
Definition IsSort {n} (x:Term nat n) := EG.holds_at (head_at x).
Definition IsNotSort {n} (x:Term nat n) := EG.holds_at (not_head_at x).
Definition Holds b := napps b [NSort 1;NClosed Top;NClosed Bottom].
Definition NotSort x := Holds (NApp (NClosed not_head) x).
Definition AtomSort x := Holds (NApp (NClosed (CMP.is_atom TSort)) x).

Theorem observer_type_sorted : Typed ε (Arrow IC.carrier GT.boolean) (𝓤 3).
Proof. RkCheck.certify_with 128. Qed.
Theorem observer_typed negate : Typed ε (observer negate) (Arrow IC.carrier GT.boolean).
Proof. destruct negate; RkCheck.certify_with 256. Qed.
Theorem head_typed : Typed ε head (Arrow IC.carrier GT.boolean).
Proof. apply observer_typed. Qed.
Theorem not_head_typed : Typed ε not_head (Arrow IC.carrier GT.boolean).
Proof. apply observer_typed. Qed.
Theorem observer_application {n}(G:Ctx nat n) negate x :
  Typed G x (lift_closed IC.carrier) ->
  Typed G (observer_at negate x) (lift_closed GT.boolean).
Proof.
  intro Hx; unfold observer_at; eapply arrow_application; [|exact Hx].
  pose proof (lift_closed_typed G _ _ (observer_typed negate)) as H.
  change (Typed G (lift_closed(observer negate))
    (Arrow (lift_closed IC.carrier) (lift_closed GT.boolean))) in H; exact H.
Qed.
Theorem head_application {n}(G:Ctx nat n)x :
  Typed G x (lift_closed IC.carrier) -> Typed G (head_at x) (lift_closed GT.boolean).
Proof. apply observer_application. Qed.
Theorem not_head_application {n}(G:Ctx nat n)x :
  Typed G x (lift_closed IC.carrier) -> Typed G (not_head_at x) (lift_closed GT.boolean).
Proof. apply observer_application. Qed.
Lemma holds_application {n}(G:Ctx nat n)b :
  Typed G b (lift_closed GT.boolean) -> Typed G (EG.holds_at b) (𝓤 1).
Proof.
  intro Hb; change (Typed G b (Π (𝓤 0) (Arrow V0 (Arrow V0 V0)))) in Hb.
  pose proof (tApp Hb (tU G 1)) as H; unfold V0 in H; structural_substitution_in H.
  assert (HT:Typed ε Top (𝓤 1)) by RkCheck.certify_with 64.
  assert (HF:Typed ε Bottom (𝓤 1)) by RkCheck.certify_with 64.
  unfold EG.holds_at; eapply arrow_application;
    [eapply arrow_application;[exact H|exact(lift_closed_typed G _ _ HT)]|
      exact(lift_closed_typed G _ _ HF)].
Qed.
Theorem IsSort_sorted {n}(G:Ctx nat n)x :
  Typed G x (lift_closed IC.carrier) -> Typed G (IsSort x) (𝓤 1).
Proof. intro H; apply holds_application,head_application,H. Qed.
Theorem IsNotSort_sorted {n}(G:Ctx nat n)x :
  Typed G x (lift_closed IC.carrier) -> Typed G (IsNotSort x) (𝓤 1).
Proof. intro H; apply holds_application,not_head_application,H. Qed.

Lemma observer_atom_closed negate t :
  app (observer negate) (IC.atom t) =ᵝ GT.point (observed_tag negate t).
Proof. destruct negate,t; apply (RkEval.convert_equal_sound 256); vm_compute; reflexivity. Qed.
Lemma observer_atom_beta {n} negate t :
  observer_at negate (@lift_closed n (IC.atom t)) =ᵝ
    lift_closed (GT.point (observed_tag negate t)).
Proof.
  exact (rename_equiv (fun i:Fin 0=>match i with end) _ _ (observer_atom_closed negate t)).
Qed.
Lemma observer_pair_schema negate :
  observer_at negate (CMP.pair_at (@var nat 2 (fsucc fzero)) (var fzero)) =ᵝ
    observer_at negate (var (fsucc fzero)).
Proof. destruct negate; apply (RkEval.convert_equal_sound 256); vm_compute; reflexivity. Qed.
Lemma observer_pair_beta {n} negate (a b:Term nat n) :
  observer_at negate (CMP.pair_at a b) =ᵝ observer_at negate a.
Proof.
  pose proof (replace_equiv (fin_match b (fin_match a (fun i:Fin 0=>match i with end)))
    _ _ (observer_pair_schema negate)) as H.
  unfold observer_at,CMP.pair_at in H; structural_substitution_in H; exact H.
Qed.
Theorem head_atom_beta {n} t :
  head_at (@lift_closed n (IC.atom t)) =ᵝ lift_closed (GT.point (sort_tag t)).
Proof. apply observer_atom_beta. Qed.
Theorem not_head_atom_beta {n} t :
  not_head_at (@lift_closed n (IC.atom t)) =ᵝ lift_closed (GT.point (negb (sort_tag t))).
Proof. apply observer_atom_beta. Qed.
Theorem head_pair_beta {n}(a b:Term nat n) : head_at(CMP.pair_at a b) =ᵝ head_at a.
Proof. apply observer_pair_beta. Qed.
Theorem not_head_pair_beta {n}(a b:Term nat n) : not_head_at(CMP.pair_at a b) =ᵝ not_head_at a.
Proof. apply observer_pair_beta. Qed.

(** One layer only: pair admission requires its raw fields, not child views. *)
Definition view_predicate := nArrow C (NSort 2).
Definition view_pair_case := npis [(201,C);(202,C)]
  (NApp (NVar 200) (Pair (NVar 201) (NVar 202))).
Definition view_fields := [(200,view_predicate)] ++
  map (fun t => (300+IC.tag_number t,NApp (NVar 200) (NClosed(IC.atom t)))) IC.tags ++
  [(205,view_pair_case)].
Definition view := close (NLam 0 C
  (npis view_fields (NApp (NVar 200) (NVar 0)))) eq_refl.
Definition View x := NApp (NClosed view) x.
Definition view_at {n}(x:Term nat n) := app(lift_closed view)x.
Definition view_atom t := close (nlams view_fields (NVar(300+IC.tag_number t)))
  (ltac:(destruct t;reflexivity)).
Definition view_pair_type := close (npis [(0,C);(1,C)] (View(Pair(NVar 0)(NVar 1)))) eq_refl.
Definition view_pair := close (nlams ([(0,C);(1,C)]++view_fields)
  (napps(NVar 205)[NVar 0;NVar 1])) eq_refl.
Theorem view_sorted : Typed ε view (Arrow IC.carrier (𝓤 4)).
Proof. RkCheck.certify_with 256. Qed.
Theorem view_type_sorted : Typed ε (Arrow IC.carrier (𝓤 4)) (𝓤 3).
Proof. RkCheck.certify_with 128. Qed.
Theorem view_atom_typed t : Typed ε (view_atom t) (app view (IC.atom t)).
Proof. destruct t; RkCheck.certify_with 256. Qed.
Theorem view_pair_type_sorted : Typed ε view_pair_type (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem view_pair_typed : Typed ε view_pair view_pair_type.
Proof. RkCheck.certify_with 512. Qed.
Theorem view_application {n}(G:Ctx nat n)x :
  Typed G x(lift_closed IC.carrier) -> Typed G(view_at x)(𝓤 4).
Proof.
  intro Hx; unfold view_at; eapply arrow_application;[|exact Hx].
  exact(lift_closed_typed G _ _ view_sorted).
Qed.
Definition view_pair_at {n}(a b:Term nat n):=NB.apply_spine(lift_closed view_pair)[a;b].
Theorem view_pair_application {n}(G:Ctx nat n)a b :
  Typed G a(lift_closed IC.carrier)->Typed G b(lift_closed IC.carrier)->
  Typed G(view_pair_at a b)(view_at(CMP.pair_at a b)).
Proof.
  intros Ha Hb;unfold view_pair_at.
  eapply NB.named_spine_application with(fields:=[(0,C);(1,C)])
    (e:=fun _=>None)(body:=View(Pair(NVar 0)(NVar 1))).
  - eapply NB.named_spine_cons;[reflexivity|exact Ha|].
    eapply NB.named_spine_cons;[reflexivity|exact Hb|constructor].
  - exact(NT.evaluate_close (npis[(0,C);(1,C)](View(Pair(NVar 0)(NVar 1))))eq_refl n(fun _=>None)).
  - reflexivity.
  - exact(lift_closed_typed G _ _ view_pair_typed).
Qed.
Definition quote_view c := match c with
  | Atom t=>view_atom t
  | StructuralCodes.Pair a b=>view_pair_at(IC.quote a)(IC.quote b)
  end.
Theorem quote_view_typed c : Typed ε(quote_view c)(view_at(IC.quote c)).
Proof.
  destruct c as [t|a b].
  - unfold quote_view,view_at;rewrite lift_closed_zero;apply view_atom_typed.
  - pose proof(view_pair_application ε (IC.quote a)(IC.quote b))as H.
    unfold CMP.pair_at in H;rewrite!lift_closed_zero in H.
    apply H;apply IC.quote_typed.
Qed.
Theorem all_raw_views c : Typed ε(IC.quote c)IC.carrier /\
  Typed ε(quote_view c)(view_at(IC.quote c)).
Proof. split;[apply IC.quote_typed|apply quote_view_typed]. Qed.

(** The observed head follows only the left branch of the raw tree. *)
Fixpoint raw_head (c:code) : bool := match c with
  | Atom t=>sort_tag t | StructuralCodes.Pair a _=>raw_head a end.
Theorem observer_quote_beta negate c : observer_at negate(IC.quote c) =ᵝ
  GT.point (if negate then negb(raw_head c) else raw_head c).
Proof.
  induction c as [t|a IHa b IHb].
  - unfold observer_at;rewrite lift_closed_zero;apply observer_atom_closed.
  - transitivity (observer_at negate(IC.quote a));[|exact IHa].
    change (observer_at negate(CMP.pair_at(IC.quote a)(IC.quote b)) =ᵝ
      observer_at negate(IC.quote a)).
    apply observer_pair_beta.
Qed.
Theorem head_quote_beta c : head_at(IC.quote c) =ᵝ GT.point(raw_head c).
Proof. exact(observer_quote_beta false c). Qed.
Theorem not_head_quote_beta c : not_head_at(IC.quote c) =ᵝ GT.point(negb(raw_head c)).
Proof. exact(observer_quote_beta true c). Qed.

(** Exact rank TWO is essential: the motive is a pair of rank-one
    assumptions implying Bottom. Atom TSort uses the first (false head)
    assumption; every other atom and every pair uses the false atom test.
    No case eliminates Bottom into an unrelated higher-rank type. *)
Definition refute_result x := nArrow(NotSort x)(nArrow(AtomSort x)(NClosed Bottom)).
Definition refute_motive := NLam 201 C (refute_result(NVar 201)).
Definition refute_motive_term := close refute_motive eq_refl.
Theorem refute_motive_typed : Typed ε refute_motive_term (Arrow IC.carrier (𝓤 2)).
Proof. RkCheck.certify_with 256. Qed.
Definition refute_atom t := close
  (nlams [(31,NotSort(NClosed(IC.atom t)));(32,AtomSort(NClosed(IC.atom t)))]
    (NVar(if sort_tag t then 31 else 32))) (ltac:(destruct t;reflexivity)).
Definition refute_pair := close
  (nlams [(201,C);(202,C);(31,NotSort(Pair(NVar 201)(NVar 202)));
    (32,AtomSort(Pair(NVar 201)(NVar 202)))] (NVar 32)) eq_refl.
Definition refute_arguments := [refute_motive] ++
  map(fun t=>NClosed(refute_atom t)) IC.tags ++ [NClosed refute_pair].
Definition refute_fields := [(0,C);(1,View(NVar 0))].
Definition refuter_type := close(npis refute_fields(refute_result(NVar 0)))eq_refl.
Definition refuter := close(nlams refute_fields(napps(NVar 1)refute_arguments))eq_refl.
Theorem refuter_type_sorted : Typed ε refuter_type (𝓤 5).
Proof. RkCheck.certify_with 512. Qed.
Theorem refuter_typed : Typed ε refuter refuter_type.
Proof. RkCheck.certify_with 1024. Qed.
Definition refute_at {n}(y v:Term nat n):=NB.apply_spine(lift_closed refuter)[y;v].
Theorem refute_application {n}(G:Ctx nat n)y v :
  Typed G y(lift_closed IC.carrier)->Typed G v(view_at y)->
  Typed G(refute_at y v)
    (Arrow(IsNotSort y)
      (Arrow(EG.holds_at(app(lift_closed(CMP.is_atom TSort))y))(lift_closed Bottom))).
Proof.
  intros Hy Hv;unfold refute_at.
  eapply NB.named_spine_application with(fields:=refute_fields)
    (e:=fun _=>None)(body:=refute_result(NVar 0)).
  - eapply NB.named_spine_cons;[reflexivity|exact Hy|].
    eapply NB.named_spine_cons;[reflexivity|exact Hv|constructor].
  - exact(NT.evaluate_close(npis refute_fields(refute_result(NVar 0)))eq_refl n(fun _=>None)).
  - reflexivity.
  - exact(lift_closed_typed G _ _ refuter_typed).
Qed.
Theorem refute_accepted {n}(G:Ctx nat n)y v h p :
  Typed G y(lift_closed IC.carrier)->Typed G v(view_at y)->
  Typed G h(IsNotSort y)->
  Typed G p(EG.holds_at(app(lift_closed(CMP.is_atom TSort))y))->
  Typed G(app(app(refute_at y v)h)p)(lift_closed Bottom).
Proof.
  intros Hy Hv Hh Hp;eapply arrow_application;[|exact Hp].
  eapply arrow_application;[apply refute_application;assumption|exact Hh].
Qed.

Definition refute_fold_arguments {n}:list(Term nat n):=
  [lift_closed refute_motive_term] ++
  map(fun t=>lift_closed(refute_atom t))IC.tags ++ [lift_closed refute_pair].
Theorem refute_beta {n}(y v:Term nat n) :
  reduces_to nat n(refute_at y v)(NB.apply_spine v refute_fold_arguments).
Proof.
  unfold refute_at,refuter; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.

(** Standard evidence is constructed from the symbolic observer law.
    This only refutes the local atom test, not the source Bottom checker. *)
Theorem not_sort_standard_beta c : raw_head c=false -> IsNotSort(IC.quote c) =ᵝ Top.
Proof.
  intro H;unfold IsNotSort.
  transitivity (EG.holds_at(GT.point(negb(raw_head c)))).
  - unfold EG.holds_at;apply beta_app;[apply beta_app;[apply beta_app;
      [apply not_head_quote_beta|reflexivity]|reflexivity]|reflexivity].
  - rewrite H;apply EG.holds_point_true_beta.
Qed.
Theorem not_sort_standard_typed c : raw_head c=false ->
  Typed ε top_proof (IsNotSort(IC.quote c)).
Proof.
  intro H;eapply tConv;[apply EG.top_proof_typed| |].
  - apply IsNotSort_sorted;rewrite lift_closed_zero;apply IC.quote_typed.
  - symmetry;apply not_sort_standard_beta,H.
Qed.
Definition standard_refuter c := app(refute_at(IC.quote c)(quote_view c))top_proof.
Theorem standard_refuter_typed c : raw_head c=false ->
  Typed ε(standard_refuter c)
    (Arrow(EG.holds_at(app(CMP.is_atom TSort)(IC.quote c)))Bottom).
Proof.
  intro Hc;unfold standard_refuter.
  pose proof(refute_application ε (IC.quote c)(quote_view c))as H.
  rewrite!lift_closed_zero in H.
  eapply arrow_application.
  - apply H;[apply IC.quote_typed|apply quote_view_typed].
  - apply not_sort_standard_typed,Hc.
Qed.

End InternalHeadObservation.
