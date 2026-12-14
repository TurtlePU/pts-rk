(** Gate 1: a SEPARATE U1-fold raw carrier, with a genuine binary checker.
    The old U0-fold carrier is unchanged. No cumulativity or eta is used.
    This checker validates both leaves recursively; it is not yet a checker
    for resource-context splitting or arbitrary original typing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalComparisonFolds.
Import ListNotations.

Module BranchingCarrier.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module F := InternalComparisonFolds.InternalComparisonFolds.
Definition fields := [(90,NSort 1)] ++
  map(fun t=>(100+IC.tag_number t,NVar 90)) IC.tags ++
  [(91,nArrow(NVar 90)(nArrow(NVar 90)(NVar 90)))].
Definition carrier := close(npis fields(NVar 90)) eq_refl.
Definition C := NClosed carrier.
Definition atom t := close(nlams fields(NVar(100+IC.tag_number t)))
  (ltac:(destruct t; reflexivity)).
Definition dispatch x := napps x ([NVar 90] ++
  map(fun t=>NVar(100+IC.tag_number t)) IC.tags ++ [NVar 91]).
Definition pair := close(nlams ([(0,C);(1,C)]++fields)
  (napps(NVar 91)[dispatch(NVar 0);dispatch(NVar 1)])) eq_refl.
Definition Node x y := napps(NClosed pair)[x;y].
Theorem carrier_sorted : Typed ε carrier (𝓤 3).
Proof. RkCheck.certify_with 256. Qed.
Theorem atom_typed t : Typed ε (atom t) carrier.
Proof. destruct t; RkCheck.certify_with 256. Qed.
Theorem pair_typed : Typed ε pair (Arrow carrier(Arrow carrier carrier)).
Proof. RkCheck.certify_with 256. Qed.
Definition PairTerm {n}(x y:Term nat n) := app(app(lift_closed pair)x)y.
Lemma PairTerm_replace {m n}(f:Fin m->Term nat n)x y :
  replace f(PairTerm x y)=PairTerm(replace f x)(replace f y).
Proof. unfold PairTerm; cbn[replace]; rewrite replace_lift_closed; reflexivity. Qed.
Lemma pair_application x y : Typed ε x carrier -> Typed ε y carrier ->
  Typed ε (PairTerm x y) carrier.
Proof. intros Hx Hy; unfold PairTerm; rewrite lift_closed_zero.
  eapply arrow_application;[|exact Hy].
  eapply arrow_application;[exact pair_typed|exact Hx]. Qed.
Fixpoint quote(d:code):closed_term :=
  match d with Atom t=>atom t | Pair x y=>PairTerm(quote x)(quote y) end.
Theorem quote_typed d : Typed ε (quote d) carrier.
Proof. induction d; cbn[quote]; [apply atom_typed|apply pair_application;assumption]. Qed.

(** Generation remains EXACT motive 4, despite the carrier change. *)
Definition case_fields := map(fun t=>(300+IC.tag_number t,
  NApp(NVar 200)(NClosed(atom t)))) IC.tags.
Definition pair_case := npis [(201,C);(202,C)]
  (nArrow(NApp(NVar 200)(NVar 201))
    (nArrow(NApp(NVar 200)(NVar 202))
      (NApp(NVar 200)(Node(NVar 201)(NVar 202))))).
Definition gen_fields := [(200,nArrow C(NSort 4))]++case_fields++[(205,pair_case)].
Definition gen := close(NLam 0 C(npis gen_fields(NApp(NVar 200)(NVar 0)))) eq_refl.
Definition G x := NApp(NClosed gen)x.
Definition use_guard h := napps h ([NVar 200]++
  map(fun t=>NVar(300+IC.tag_number t)) IC.tags++[NVar 205]).
Definition gen_atom t := close(nlams gen_fields(NVar(300+IC.tag_number t)))
  (ltac:(destruct t;reflexivity)).
Definition gen_pair := close(nlams ([(0,C);(1,C);(2,G(NVar 0));(3,G(NVar 1))]++gen_fields)
  (napps(NVar 205)[NVar 0;NVar 1;use_guard(NVar 2);use_guard(NVar 3)])) eq_refl.
Definition Gen {n}(x:Term nat n) := app(lift_closed gen)x.
Definition gen_pair_type := Π carrier(Π(lift_closed carrier)
  (Arrow(Gen(var(fsucc fzero)))(Arrow(Gen(var fzero))
    (Gen(PairTerm(var(fsucc fzero))(var fzero)))))).
Theorem gen_sorted : Typed ε gen (Arrow carrier(𝓤 6)).
Proof. RkCheck.certify_with 512. Qed.
Theorem gen_atom_typed t : Typed ε (gen_atom t)(app gen(atom t)).
Proof. destruct t;RkCheck.certify_with 512. Qed.
Theorem gen_pair_type_sorted : Typed ε gen_pair_type (𝓤 7).
Proof. RkCheck.certify_with 512. Qed.
Theorem gen_pair_typed : Typed ε gen_pair gen_pair_type.
Proof. RkCheck.certify_with 512. Qed.
Lemma Gen_replace {m n}(f:Fin m->Term nat n)x :
  replace f(Gen x)=Gen(replace f x).
Proof. unfold Gen;cbn[replace];rewrite replace_lift_closed;reflexivity. Qed.
Lemma gen_pair_application x y gx gy :
  Typed ε x carrier -> Typed ε y carrier ->
  Typed ε gx(app gen x) -> Typed ε gy(app gen y) ->
  Typed ε (app(app(app(app gen_pair x)y)gx)gy)(app gen(PairTerm x y)).
Proof.
  intros Hx Hy Hgx Hgy;pose proof(tApp gen_pair_typed Hx) as H.
  unfold gen_pair_type in H;structural_substitution_in H.
  repeat rewrite Gen_replace in H;repeat rewrite PairTerm_replace in H.
  cbn[replace transpose fin_match]in H.
  pose proof(tApp H Hy)as K;structural_substitution_in K.
  repeat rewrite Gen_replace in K;repeat rewrite PairTerm_replace in K.
  cbn[replace transpose fin_match]in K;rewrite !replace_shift_substitution in K.
  unfold Gen,PairTerm in K;rewrite !lift_closed_zero in K.
  unfold PairTerm;rewrite lift_closed_zero.
  eapply arrow_application;[|exact Hgy]. eapply arrow_application;[exact K|exact Hgx].
Qed.
Fixpoint generation4(d:code):closed_term :=
  match d with
  | Atom t=>gen_atom t
  | Pair x y=>app(app(app(app gen_pair(quote x))(quote y))(generation4 x))(generation4 y)
  end.
Theorem generation4_typed d : Typed ε (generation4 d)(app gen(quote d)).
Proof. induction d;cbn[generation4 quote];[apply gen_atom_typed|].
  apply gen_pair_application;auto using quote_typed. Qed.
Theorem all_raw_generated d : Typed ε (quote d)carrier /\
  Typed ε (generation4 d)(app gen(quote d)).
Proof. split;[apply quote_typed|apply generation4_typed]. Qed.

(** Bool:U1 is a legal result of THIS raw fold. The AND implementation and
    Boolean representation are the already checked shared ones. *)
Definition leaf_accept t := Nat.eqb(IC.tag_number t)0.
Definition checker := close(NLam 0 C(napps(NVar 0)
  ([NClosed GT.boolean]++map(fun t=>NClosed(GT.point(leaf_accept t)))IC.tags++
    [NClosed F.conjunction]))) eq_refl.
Definition Check x := NApp(NClosed checker)x.
Definition Holds b := napps b[NSort 1;NClosed Top;NClosed Bottom].
Definition Valid x := Holds(Check x).
Definition validity := close(NLam 0 C(Valid(NVar 0)))eq_refl.
Theorem checker_typed : Typed ε checker(Arrow carrier GT.boolean).
Proof. RkCheck.certify_with 512. Qed.
Theorem validity_sorted : Typed ε validity(Arrow carrier(𝓤 1)).
Proof. RkCheck.certify_with 512. Qed.
Definition check_at {n}(d:Term nat n) := app(lift_closed checker)d.
Lemma checker_atom_beta t : check_at(atom t) =ᵝ GT.point(leaf_accept t).
Proof. destruct t;apply(RkEval.convert_equal_sound 512);vm_compute;reflexivity. Qed.
Lemma checker_pair_schema :
  check_at(PairTerm(@var nat 2(fsucc fzero))(var fzero)) =ᵝ
  app(app(lift_closed F.conjunction)(check_at(var(fsucc fzero))))(check_at(var fzero)).
Proof. apply(RkEval.convert_equal_sound 512);vm_compute;reflexivity. Qed.
Lemma checker_pair_beta(x y:closed_term) : check_at(PairTerm x y) =ᵝ
  app(app F.conjunction(check_at x))(check_at y).
Proof.
  pose proof(replace_equiv(fin_match y(fin_match x(fun i:Fin 0=>match i with end)))
    _ _ checker_pair_schema)as H.
  unfold check_at,PairTerm in H;structural_substitution_in H;exact H.
Qed.
Fixpoint accepted(d:code):bool :=
  match d with Atom t=>leaf_accept t | Pair x y=>andb(accepted x)(accepted y) end.
Theorem checker_quote_beta d : app checker(quote d) =ᵝ GT.point(accepted d).
Proof.
  induction d as[t|x IHx y IHy];cbn[accepted quote].
  - exact(checker_atom_beta t).
  - etransitivity;[exact(checker_pair_beta(quote x)(quote y))|].
    transitivity(app(app F.conjunction(GT.point(accepted x)))(GT.point(accepted y))).
    + apply beta_app;[apply beta_app;[reflexivity|exact IHx]|exact IHy].
    + apply F.conjunction_beta.
Qed.
Theorem accepted_pair x y : accepted(Pair x y)=true <->
  accepted x=true /\ accepted y=true.
Proof. cbn;apply andb_true_iff. Qed.
Theorem rejected_second : accepted(Pair(Atom NZero)(Atom POne))=false.
Proof. reflexivity. Qed.
End BranchingCarrier.
Print Assumptions BranchingCarrier.carrier_sorted.
Print Assumptions BranchingCarrier.checker_typed.
Print Assumptions BranchingCarrier.gen_sorted.
Print Assumptions BranchingCarrier.generation4_typed.
Print Assumptions BranchingCarrier.checker_quote_beta.
Print Assumptions BranchingCarrier.accepted_pair.
