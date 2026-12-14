(** The original independent comparison Trace implies exact-rank-one
    observation agreement for arbitrary represented trace witnesses.
    The three concrete handlers use the original comparison operations.
    No output equation, model or soundness conclusion is a trace field. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier GuardedTables
  InternalCodeComparison InternalExecutionGraph InternalComparisonGraph BooleanAgreement
  NamedTemplates NamedBeta RepresentedCheckerClauses.
Import ListNotations.

Module ComparisonTraceAgreement.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module BA := BooleanAgreement.BooleanAgreement.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition Observation x y z b := IG.Same (IG.Compare x y z) b.
Definition motive := nlams IG.indices
  (Observation (NVar 0) (NVar 1) (NVar 2) (NVar 3)).
Definition atom_body t := NApp (NClosed EG.same_refl)
  (IG.Compare (NClosed (IC.atom t)) (NVar 201) (IG.AtomZip t (NVar 201))).
Definition atom_handler t := close (NLam 201 IG.C (atom_body t))
  (ltac:(destruct t; reflexivity)).
Definition atom_handler_type t := close (NPi 201 IG.C
  (Observation (NClosed (IC.atom t)) (NVar 201) (IG.AtomZip t (NVar 201)) (IG.Test t (NVar 201))))
  (ltac:(destruct t; reflexivity)).
Definition pair_atom_body t := NApp (NClosed EG.same_refl)
  (IG.Compare (IG.Pair (NVar 201) (NVar 202)) (NClosed (IC.atom t))
    (IG.PairAtomZip t (NVar 201) (NVar 202))).
Definition pair_atom_handler t := close
  (nlams [(201,IG.C);(202,IG.C)] (pair_atom_body t))
  (ltac:(destruct t; reflexivity)).
Definition pair_atom_handler_type t := close (npis [(201,IG.C);(202,IG.C)]
  (Observation (IG.Pair (NVar 201) (NVar 202)) (NClosed (IC.atom t))
    (IG.PairAtomZip t (NVar 201) (NVar 202)) (NClosed (GT.point false))))
  (ltac:(destruct t; reflexivity)).
Definition pair_fields := IG.pair_args ++
  [(209,Observation (NVar 201) (NVar 203) (NVar 205) (NVar 207));
   (210,Observation (NVar 202) (NVar 204) (NVar 206) (NVar 208))].
Definition pair_body := napps (NClosed EG.same_and)
  [IG.Compare (NVar 201) (NVar 203) (NVar 205);
   IG.Compare (NVar 202) (NVar 204) (NVar 206);
   NVar 207;NVar 208;NVar 209;NVar 210].
Definition pair_result := Observation
  (IG.Pair (NVar 201) (NVar 202)) (IG.Pair (NVar 203) (NVar 204))
  (IG.PairZip (NVar 201) (NVar 202) (NVar 203) (NVar 204) (NVar 205) (NVar 206))
  (IG.And (NVar 207) (NVar 208)).
Definition pair_handler := close (nlams pair_fields pair_body) eq_refl.
Definition pair_handler_type := close (npis pair_fields pair_result) eq_refl.

Lemma variable_at {n} (G : Ctx nat n) i A :
  G !! i = A -> Typed G (var i) A.
Proof. intro H; rewrite <- H; apply tV. Qed.
Lemma rename_closed_any {n} (rho : Fin 0 -> Fin n) t :
  rename rho t = lift_closed t.
Proof. unfold lift_closed; apply rename_ext; intro i; exact (match i with end). Qed.
Lemma closed_evaluation t ok u :
  NT.evaluate t (fun _=>None) = Some u -> close t ok = u.
Proof.
  intro H; pose proof (NT.evaluate_close t ok 0 (fun _=>None)) as K.
  rewrite lift_closed_zero in K; congruence.
Qed.
Ltac expose_close :=
  repeat match goal with
  | |- context[close ?t ?ok] =>
    rewrite (closed_evaluation t ok _ eq_refl)
  end.
Ltac local_variable :=
  eapply variable_at; cbn [Context.index]; unfold shift;
  repeat first [progress rewrite rename_application | progress rewrite rename_comp
    | progress rewrite rename_lift_closed | progress rewrite rename_closed_any]; reflexivity.

Local Opaque IC.carrier IC.atom IC.pair GT.boolean GT.point CMP.zip CMP.compare
  CMP.atom_zip CMP.pair_atom_zip CMP.pair_pair_zip CMP.is_atom CMP.conjunction
  EG.same EG.same_refl EG.same_and.

Theorem atom_handler_typed t : Typed ε (atom_handler t) (atom_handler_type t).
Proof.
  unfold atom_handler,atom_handler_type; expose_close; rewrite ?lift_closed_zero.
  eapply tLam; [apply IC.carrier_sorted|].
  apply IG.atom_observation_agreement; local_variable.
Qed.
Theorem pair_atom_handler_typed t : Typed ε (pair_atom_handler t) (pair_atom_handler_type t).
Proof.
  unfold pair_atom_handler,pair_atom_handler_type; expose_close; rewrite ?lift_closed_zero.
  eapply tLam; [apply IC.carrier_sorted|].
  eapply tLam; [exact (lift_closed_typed _ _ _ IC.carrier_sorted)|].
  apply IG.pair_atom_observation_agreement; local_variable.
Qed.
Theorem pair_handler_typed : Typed ε pair_handler pair_handler_type.
Proof.
  unfold pair_handler,pair_handler_type; expose_close; rewrite ?lift_closed_zero.
  eapply tLam; [apply IC.carrier_sorted|].
  do 3 (eapply tLam; [exact (lift_closed_typed _ _ _ IC.carrier_sorted)|]).
  do 2 (eapply tLam; [apply IG.zip_application; local_variable|]).
  do 2 (eapply tLam; [exact (lift_closed_typed _ _ _ GT.boolean_sorted)|]).
  do 2 (eapply tLam; [apply BA.same_application;
    [apply IG.compare_application; local_variable|local_variable]|]).
  apply IG.pair_pair_observation_agreement; local_variable.
Qed.


(** Instantiate the rank-three observation motive using structural beta
    conversion and the three independently proved local handlers. *)
Definition motive_term := close motive eq_refl.
Definition motive_type := close (npis IG.indices (NSort 3)) eq_refl.
Local Opaque IC.carrier IC.atom IC.pair GT.boolean GT.point CMP.zip CMP.compare
  CMP.atom_zip CMP.pair_atom_zip CMP.pair_pair_zip CMP.is_atom CMP.conjunction
  EG.same EG.same_refl EG.same_and.
Theorem motive_typed : Typed ε motive_term motive_type.
Proof.
 unfold motive_term,motive_type; expose_close; rewrite ?lift_closed_zero.
 eapply tLam; [apply IC.carrier_sorted|].
 eapply tLam; [exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply tLam; [apply IG.zip_application;local_variable|].
 eapply tLam; [exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 apply BA.same_application; [apply IG.compare_application;local_variable|local_variable].
Qed.
Definition observe_at {n} (x y z b : Term nat n) :=
 NB.apply_spine(lift_closed motive_term)[x;y;z;b].
Theorem observe_sorted {n}(G:Ctx nat n)x y z b :
 Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
 Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
 Typed G(observe_at x y z b)(𝓤 3).
Proof.
 intros Hx Hy Hz Hb;unfold observe_at.
 eapply NB.named_spine_application with(fields:=IG.indices)(e:=fun _=>None)(body:=NSort 3).
 - eapply NB.named_spine_cons;[reflexivity|exact Hx|].
   eapply NB.named_spine_cons;[reflexivity|exact Hy|].
   eapply NB.named_spine_cons;[reflexivity|exact Hz|].
   eapply NB.named_spine_cons;[reflexivity|exact Hb|constructor].
 - exact(NT.evaluate_close (npis IG.indices(NSort 3))eq_refl n(fun _=>None)).
 - reflexivity.
 - exact(lift_closed_typed G _ _ motive_typed).
Qed.
Theorem observe_beta {n}(x y z b:Term nat n):
 reduces_to nat n(observe_at x y z b)(EG.same_at(CMP.compare_at x y z)b).
Proof.
 unfold observe_at,motive_term,motive;eapply RC.closed_spine_reduce;
 [repeat constructor|reflexivity].
Qed.
Definition AtM x y z b:=napps(NClosed motive_term)[x;y;z;b].
Definition atom_case_type t:=close(NPi 201 IG.C
 (AtM(NClosed(IC.atom t))(NVar 201)(IG.AtomZip t(NVar 201))(IG.Test t(NVar 201))))
 (ltac:(destruct t;reflexivity)).
Definition pair_atom_case_type t:=close(npis[(201,IG.C);(202,IG.C)]
 (AtM(IG.Pair(NVar 201)(NVar 202))(NClosed(IC.atom t))
  (IG.PairAtomZip t(NVar 201)(NVar 202))(NClosed(GT.point false))))
 (ltac:(destruct t;reflexivity)).
Definition motive_pair_fields := IG.pair_args ++
 [(209,AtM(NVar 201)(NVar 203)(NVar 205)(NVar 207));
  (210,AtM(NVar 202)(NVar 204)(NVar 206)(NVar 208))].
Definition pair_case_type:=close(npis motive_pair_fields
 (AtM(IG.Pair(NVar 201)(NVar 202))(IG.Pair(NVar 203)(NVar 204))
  (IG.PairZip(NVar 201)(NVar 202)(NVar 203)(NVar 204)(NVar 205)(NVar 206))
  (IG.And(NVar 207)(NVar 208))))eq_refl.
Local Opaque motive_term.
Theorem atom_case_sorted t:Typed ε(atom_case_type t)(𝓤 3).
Proof.
 unfold atom_case_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=3));[apply IC.carrier_sorted|].
 apply observe_sorted.
 - exact(lift_closed_typed _ _ _ (IC.atom_typed t)).
 - local_variable.
 - apply IG.atom_zip_application;local_variable.
 - apply IG.is_atom_application;local_variable.
Qed.
Theorem pair_atom_case_sorted t:Typed ε(pair_atom_case_type t)(𝓤 3).
Proof.
 unfold pair_atom_case_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=3));[apply IC.carrier_sorted|].
 eapply(tPi(a:=2)(b:=3));[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 apply observe_sorted.
 - apply IG.pair_application;local_variable.
 - exact(lift_closed_typed _ _ _ (IC.atom_typed t)).
 - apply IG.pair_atom_zip_application;local_variable.
 - exact(lift_closed_typed _ _ _ (GT.point_typed false)).
Qed.
Theorem pair_case_sorted:Typed ε pair_case_type(𝓤 5).
Proof.
 unfold pair_case_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=5));[apply IC.carrier_sorted|].
 do 3(eapply(tPi(a:=2)(b:=5));[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|]).
 eapply(tPi(a:=4)(b:=5));[apply IG.zip_application;local_variable|].
 eapply(tPi(a:=4)(b:=4));[apply IG.zip_application;local_variable|].
 do 2(eapply(tPi(a:=1)(b:=4));[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|]).
 eapply(tPi(a:=3)(b:=4));[apply observe_sorted;local_variable|].
 eapply(tPi(a:=3)(b:=3));[apply observe_sorted;local_variable|].
 apply observe_sorted.
 - apply IG.pair_application;local_variable.
 - apply IG.pair_application;local_variable.
 - apply IG.pair_pair_zip_application;local_variable.
 - apply IG.conjunction_application;local_variable.
Qed.
Theorem atom_case_equiv t:atom_case_type t =ᵝ atom_handler_type t.
Proof.
 unfold atom_case_type,atom_handler_type;expose_close.
 apply beta_pi;[apply beta_refl|].
 apply DirectREval.RkEval.reduction_equiv,observe_beta.
Qed.
Theorem pair_atom_case_equiv t:pair_atom_case_type t =ᵝ pair_atom_handler_type t.
Proof.
 unfold pair_atom_case_type,pair_atom_handler_type;expose_close.
 do 2(apply beta_pi;[apply beta_refl|]).
 apply DirectREval.RkEval.reduction_equiv,observe_beta.
Qed.
Theorem pair_case_equiv:pair_case_type =ᵝ pair_handler_type.
Proof.
 unfold pair_case_type,pair_handler_type;expose_close.
 do 8(apply beta_pi;[apply beta_refl|]).
 do 2(apply beta_pi;[apply DirectREval.RkEval.reduction_equiv,observe_beta|]).
 apply DirectREval.RkEval.reduction_equiv,observe_beta.
Qed.
Theorem atom_case_typed t:Typed ε(atom_handler t)(atom_case_type t).
Proof. exact(tConv(atom_handler_typed t)(atom_case_sorted t)(beta_sym(atom_case_equiv t))). Qed.
Theorem pair_atom_case_typed t:Typed ε(pair_atom_handler t)(pair_atom_case_type t).
Proof. exact(tConv(pair_atom_handler_typed t)(pair_atom_case_sorted t)(beta_sym(pair_atom_case_equiv t))). Qed.
Theorem pair_case_typed:Typed ε pair_handler pair_case_type.
Proof. exact(tConv pair_handler_typed pair_case_sorted(beta_sym pair_case_equiv)). Qed.

(** Eliminate the literal Trace telescope using original application rules.
    Well-formedness is used here only for the native subject-reduction step;
    the final arbitrary-open agreement_application has no such premise. *)
Local Opaque atom_handler pair_atom_handler pair_handler.
Lemma lifted_evaluation {n} t ok u:
 @NT.evaluate n t(fun _=>None)=Some u->lift_closed(close t ok)=u.
Proof. intro H;pose proof(NT.evaluate_close t ok n(fun _=>None))as K;congruence. Qed.
Ltac normalize_case H:=
 unfold atom_case_type,pair_atom_case_type,pair_case_type in H;
 repeat match type of H with
 | context[@lift_closed ?n(close ?t ?ok)]=>rewrite(@lifted_evaluation n t ok _ eq_refl)in H
 end;
 repeat progress rewrite <-lift_closed_shift;
 exact H.
Definition index_env {n}(x y z b:Term nat n):=
 NT.update(NT.update(NT.update(NT.update(fun _=>None)0 x)1 y)2 z)3 b.
Definition trace_body_at {n}(x y z b:Term nat n):=
 RC.open_term(npis IG.fields(IG.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
 (index_env x y z b)eq_refl.
Theorem trace_body_beta {n}(x y z b:Term nat n):
 reduces_to nat n(IG.trace_at x y z b)(trace_body_at x y z b).
Proof.
 change(reduces_to nat n(NB.apply_spine(lift_closed IG.trace)[x;y;z;b])
   (trace_body_at x y z b)).
 unfold IG.trace.
 eapply RC.closed_spine_reduce;[repeat constructor|reflexivity].
Qed.
Definition arguments {n}:list(Term nat n):=[lift_closed motive_term]++
 map(fun t=>lift_closed(atom_handler t))IC.tags++
 map(fun t=>lift_closed(pair_atom_handler t))IC.tags++[lift_closed pair_handler].
Definition consume_at {n}(p:Term nat n):=NB.apply_spine p arguments.
Theorem consume_observe_typed {n}(G:Ctx nat n)x y z b p:
 @wf nat RankSorts n G ->
 Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
 Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
 Typed G p(IG.trace_at x y z b)->
 Typed G(consume_at p)(observe_at x y z b).
Proof.
 intros W Hx Hy Hz Hb Hp.
 assert(HT:Typed G(trace_body_at x y z b)(𝓤 6)).
 { eapply subject_reduction';[exact(IG.trace_application G x y z b Hx Hy Hz Hb)|exact W|apply trace_body_beta]. }
 pose proof(tConv Hp HT(DirectREval.RkEval.reduction_equiv _ _ (trace_body_beta x y z b)))as HP.
 unfold consume_at.
 eapply NB.named_spine_application with(fields:=IG.fields)(e:=index_env x y z b)
 (body:=IG.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)).
 - unfold arguments,IG.fields,IC.tags;cbn[map List.app].
   repeat(eapply NB.named_spine_cons;[reflexivity|
     lazymatch goal with
     | |- Typed _ (lift_closed motive_term) _ => exact(lift_closed_typed G _ _ motive_typed)
     | |- Typed _ (lift_closed(atom_handler ?t)) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (atom_case_typed t))as H;normalize_case H
     | |- Typed _ (lift_closed(pair_atom_handler ?t)) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (pair_atom_case_typed t))as H;normalize_case H
     | |- Typed _ (lift_closed pair_handler) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ pair_case_typed)as H;normalize_case H
     end|]).
   constructor.
 - exact(RC.open_term_evaluates
     (npis IG.fields(IG.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
     (index_env x y z b)eq_refl).
 - reflexivity.
 - exact HP.
Qed.

(** The complete closed PTS program has its full type at rank seven. *)
Local Opaque IG.trace.
Lemma shift_trace_at {n}(x y z b:Term nat n):
 shift(IG.trace_at x y z b)=IG.trace_at(shift x)(shift y)(shift z)(shift b).
Proof. unfold shift,IG.trace_at;rewrite!rename_application,rename_lift_closed;reflexivity. Qed.
Lemma trace_variable {n}(G:Ctx nat n)x y z b:
 Typed(G & IG.trace_at x y z b)(var fzero)
 (IG.trace_at(shift x)(shift y)(shift z)(shift b)).
Proof. rewrite <-shift_trace_at;exact(tV(G & IG.trace_at x y z b)fzero). Qed.
Theorem consume_same_typed {n}(G:Ctx nat n)x y z b p:
 @wf nat RankSorts n G ->
 Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
 Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
 Typed G p(IG.trace_at x y z b)->
 Typed G(consume_at p)(EG.same_at(CMP.compare_at x y z)b).
Proof.
 intros W Hx Hy Hz Hb Hp.
 eapply tConv.
 - exact(consume_observe_typed G x y z b p W Hx Hy Hz Hb Hp).
 - apply BA.same_application;[exact(IG.compare_application G x y z Hx Hy Hz)|exact Hb].
 - apply DirectREval.RkEval.reduction_equiv,observe_beta.
Qed.
Definition agreement_args := [NClosed motive_term] ++
 map(fun t=>NClosed(atom_handler t))IC.tags ++
 map(fun t=>NClosed(pair_atom_handler t))IC.tags ++ [NClosed pair_handler].
Definition agreement_fields := IG.indices ++ [(4,IG.Trace(NVar 0)(NVar 1)(NVar 2)(NVar 3))].
Definition agreement_body := napps(NVar 4)agreement_args.
Definition agreement_type := close(npis agreement_fields(Observation(NVar 0)(NVar 1)(NVar 2)(NVar 3)))eq_refl.
Definition agreement := close(nlams agreement_fields agreement_body)eq_refl.
Theorem agreement_type_sorted:Typed ε agreement_type(𝓤 7).
Proof.
 unfold agreement_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=7));[apply IC.carrier_sorted|].
 eapply(tPi(a:=2)(b:=7));[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply(tPi(a:=4)(b:=7));[apply IG.zip_application;local_variable|].
 eapply(tPi(a:=1)(b:=7));[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 eapply(tPi(a:=6)(b:=3));[apply IG.trace_application;local_variable|].
 apply BA.same_application;[apply IG.compare_application;local_variable|local_variable].
Qed.
Theorem agreement_typed:Typed ε agreement agreement_type.
Proof.
 unfold agreement,agreement_type;expose_close;rewrite?lift_closed_zero.
 eapply tLam;[apply IC.carrier_sorted|].
 eapply tLam;[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply tLam;[apply IG.zip_application;local_variable|].
 eapply tLam;[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 eapply tLam;[apply IG.trace_application;local_variable|].
 eapply(consume_same_typed _
   (var(fsucc(fsucc(fsucc(fsucc fzero)))))
   (var(fsucc(fsucc(fsucc fzero))))(var(fsucc(fsucc fzero)))
   (var(fsucc fzero))(var fzero)).
 - eapply wf_cons;[|apply IG.trace_application;local_variable].
   eapply wf_cons;[|exact(lift_closed_typed _ _ _ GT.boolean_sorted)].
   eapply wf_cons;[|apply IG.zip_application;local_variable].
   eapply wf_cons;[|exact(lift_closed_typed _ _ _ IC.carrier_sorted)].
   eapply wf_cons;[constructor|apply IC.carrier_sorted].
 - local_variable.
 - local_variable.
 - local_variable.
 - local_variable.
 - exact(trace_variable _ (var(fsucc(fsucc(fsucc fzero))))
     (var(fsucc(fsucc fzero)))(var(fsucc fzero))(var fzero)).
Qed.

Definition agreement_at {n} (x y z b p : Term nat n) :=
  NB.apply_spine (lift_closed agreement) [x;y;z;b;p].
Theorem agreement_application {n} (G : Ctx nat n) x y z b p :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) -> Typed G b (lift_closed GT.boolean) ->
  Typed G p (IG.trace_at x y z b) ->
  Typed G (agreement_at x y z b p) (EG.same_at (CMP.compare_at x y z) b).
Proof.
  intros Hx Hy Hz Hb Hp; unfold agreement_at.
  eapply NB.named_spine_application with (fields:=agreement_fields) (e:=fun _=>None)
    (body:=Observation (NVar 0) (NVar 1) (NVar 2) (NVar 3)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hx|].
    eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hz|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hp|constructor].
  - exact (NT.evaluate_close (npis agreement_fields
      (Observation (NVar 0) (NVar 1) (NVar 2) (NVar 3))) eq_refl n (fun _=>None)).
  - reflexivity.
  - exact(lift_closed_typed G _ _ agreement_typed).
Qed.

Definition motive_at {n} : Term nat n := lift_closed motive_term.
Definition fold_arguments {n} : list (Term nat n) := [motive_at] ++
  map (fun t => lift_closed (atom_handler t)) IC.tags ++
  map (fun t => lift_closed (pair_atom_handler t)) IC.tags ++ [lift_closed pair_handler].
Definition fold_at {n} (p : Term nat n) := NB.apply_spine p fold_arguments.
Theorem agreement_beta {n} (x y z b p : Term nat n) :
  reduces_to nat n (agreement_at x y z b p) (fold_at p).
Proof.
  unfold agreement_at,agreement; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.




Local Transparent atom_handler pair_atom_handler pair_handler.
Theorem atom_handler_beta {n} t (y : Term nat n) :
  reduces_to nat n (app (lift_closed (atom_handler t)) y)
    (app (lift_closed EG.same_refl)
      (CMP.compare_at (lift_closed(IC.atom t)) y
        (app (lift_closed(CMP.atom_zip t)) y))).
Proof.
  unfold atom_handler.
  change (reduces_to nat n
    (NB.apply_spine (lift_closed(close (nlams [(201,IG.C)] (atom_body t))
      (ltac:(destruct t;reflexivity)))) [y])
    (app (lift_closed EG.same_refl)
      (CMP.compare_at (lift_closed(IC.atom t)) y
        (app (lift_closed(CMP.atom_zip t)) y)))).
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem pair_atom_handler_beta {n} t (a b : Term nat n) :
  reduces_to nat n (NB.apply_spine (lift_closed(pair_atom_handler t)) [a;b])
    (app (lift_closed EG.same_refl)
      (CMP.compare_at (CMP.pair_at a b) (lift_closed(IC.atom t))
        (NB.apply_spine (lift_closed(CMP.pair_atom_zip t)) [a;b]))).
Proof.
  unfold pair_atom_handler; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.
Theorem pair_handler_beta {n} (a b c d z w p q h k : Term nat n) :
  reduces_to nat n
    (NB.apply_spine (lift_closed pair_handler) [a;b;c;d;z;w;p;q;h;k])
    (NB.apply_spine (lift_closed EG.same_and)
      [CMP.compare_at a c z;CMP.compare_at b d w;p;q;h;k]).
Proof.
  unfold pair_handler; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.

End ComparisonTraceAgreement.
