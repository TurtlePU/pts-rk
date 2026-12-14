(** Negative head comparison by a continuation-strengthened guarded fold.
    Independent atom-leaf views are structural evidence, not denial.  Pair
    descent carries the RIGHT Boolean output as an opaque suffix, so no
    unrestricted Boolean canonicity or higher-rank Bottom elimination is used. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting
  Congruence DefEq Preservation.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectREval DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalCodeComparison InternalExecutionGraph InternalComparisonGraph
  InternalHeadObservation HeadContinuation GuardedComparisonTrace
  ComparisonTraceAgreement NamedTemplates NamedBeta RepresentedCheckerClauses.
Import ListNotations.

Module GuardedHeadComparison.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module CMP := InternalCodeComparison.InternalCodeComparison.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module IG := InternalComparisonGraph.InternalComparisonGraph.
Module IH := InternalHeadObservation.InternalHeadObservation.
Module HC := HeadContinuation.HeadContinuation.
Module GCT := GuardedComparisonTrace.GuardedComparisonTrace.
Module TA := ComparisonTraceAgreement.ComparisonTraceAgreement.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.

Definition unit2 := Arrow Top Top.
Definition inhabit2 := close (NLam 90 (NClosed Top) (NVar 90)) eq_refl.
Theorem unit2_sorted : Typed ε unit2 (𝓤 2).
Proof. RkCheck.certify_with 64. Qed.
Theorem inhabit2_typed : Typed ε inhabit2 unit2.
Proof. RkCheck.certify_with 64. Qed.
Definition Sort x := IH.Holds (NApp (NClosed IH.head) x).
Definition suffix_fields x y b :=
  [(90,NClosed unit2);(91,Sort x);(92,IH.NotSort y);(93,IG.B);
   (94,IH.Holds (IG.And b (NVar 93)))].
Definition Result x y b := npis (suffix_fields x y b) (NClosed Bottom).
Definition result_fields := [(0,IG.C);(1,IG.C);(3,IG.B)].
Definition result_term := close (nlams result_fields (Result (NVar 0) (NVar 1) (NVar 3))) eq_refl.
Definition result_type := close (npis result_fields (NSort 3)) eq_refl.
Theorem result_typed : Typed ε result_term result_type.
Proof. RkCheck.certify_with 512. Qed.
Definition result_at {n}(x y b:Term nat n) := RC.open_term
  (Result (NVar 0) (NVar 1) (NVar 3))
  (NT.update (NT.update (NT.update (fun _=>None) 0 x) 1 y) 3 b) eq_refl.
Theorem result_sorted {n}(G:Ctx nat n)x y b :
  @wf nat RankSorts n G ->
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G b(lift_closed GT.boolean)->Typed G(result_at x y b)(𝓤 3).
Proof.
  intros W Hx Hy Hb.
  assert (H:Typed G(NB.apply_spine(lift_closed result_term)[x;y;b])(𝓤 3)).
  { eapply NB.named_spine_application with(fields:=result_fields)(e:=fun _=>None)(body:=NSort 3).
  - eapply NB.named_spine_cons;[reflexivity|exact Hx|].
    eapply NB.named_spine_cons;[reflexivity|exact Hy|].
    eapply NB.named_spine_cons;[reflexivity|exact Hb|constructor].
  - exact(NT.evaluate_close(npis result_fields(NSort 3))eq_refl n(fun _=>None)).
  - reflexivity.
  - exact(lift_closed_typed G _ _ result_typed). }
  eapply subject_reduction';[exact H|exact W|].
  unfold result_term; eapply RC.closed_spine_reduce;[repeat constructor|reflexivity].
Qed.

Definition motive := nlams IG.indices (Result (NVar 0) (NVar 1) (NVar 3)).
Definition motive_term := close motive eq_refl.
Definition motive_type := close (npis IG.indices (NSort 3)) eq_refl.
Theorem motive_typed : Typed ε motive_term motive_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition atom_fields := [(201,IG.C);(211,IH.View (NVar 201))].
Definition atom_result t := Result (NClosed(IC.atom t)) (NVar 201) (IG.Test t(NVar 201)).
Definition atom_body t := if IH.sort_tag t then
  napps(NClosed HC.refuter)[NVar 201;NVar 211;NVar 92;NVar 93;NVar 94]
  else NVar 91.
Definition atom_handler t := close(nlams
  (atom_fields++suffix_fields (NClosed(IC.atom t))(NVar 201)(IG.Test t(NVar 201)))
  (atom_body t))(ltac:(destruct t;reflexivity)).
Definition atom_handler_type t := close(npis atom_fields(atom_result t))eq_refl.
Theorem atom_handler_typed t : Typed ε(atom_handler t)(atom_handler_type t).
Proof. destruct t; RkCheck.certify_with 4096. Qed.
Definition pair_atom_fields := [(201,IG.C);(202,IG.C)].
Definition pair_atom_result t := Result (IG.Pair(NVar 201)(NVar 202))
  (NClosed(IC.atom t))(NClosed(GT.point false)).
Definition pair_atom_handler t := close(nlams
  (pair_atom_fields++suffix_fields (IG.Pair(NVar 201)(NVar 202))
    (NClosed(IC.atom t))(NClosed(GT.point false))) (NVar 94))eq_refl.
Definition pair_atom_handler_type t := close(npis pair_atom_fields(pair_atom_result t))eq_refl.
Theorem pair_atom_handler_typed t : Typed ε(pair_atom_handler t)(pair_atom_handler_type t).
Proof. destruct t; RkCheck.certify_with 1024. Qed.
Definition pair_fields := IG.pair_args ++
  [(209,Result(NVar 201)(NVar 203)(NVar 207));
   (210,Result(NVar 202)(NVar 204)(NVar 208))].
Definition pair_result := Result (IG.Pair(NVar 201)(NVar 202))
  (IG.Pair(NVar 203)(NVar 204))(IG.And(NVar 207)(NVar 208)).
Definition pair_body := napps(NVar 209)
  [NVar 90;NVar 91;NVar 92;IG.And(NVar 208)(NVar 93);NVar 94].
Definition pair_handler := close(nlams(pair_fields++suffix_fields
  (IG.Pair(NVar 201)(NVar 202))(IG.Pair(NVar 203)(NVar 204))
  (IG.And(NVar 207)(NVar 208)))pair_body)eq_refl.
Definition pair_handler_type := close(npis pair_fields pair_result)eq_refl.
Theorem pair_handler_typed : Typed ε pair_handler pair_handler_type.
Proof. RkCheck.certify_with 4096. Qed.


Ltac expose_close := TA.expose_close.
Ltac local_variable := TA.local_variable.
Ltac context_wf :=
 repeat (eapply wf_cons;[|first
   [apply GCT.trace_application;local_variable
   |apply IG.zip_application;local_variable
   |exact(lift_closed_typed _ _ _ IC.carrier_sorted)
   |exact(lift_closed_typed _ _ _ GT.boolean_sorted)
   |apply IC.carrier_sorted]]); constructor.
Local Opaque IC.carrier IC.atom IC.pair GT.boolean GT.point CMP.zip CMP.compare
 CMP.atom_zip CMP.pair_atom_zip CMP.pair_pair_zip CMP.is_atom CMP.conjunction
 IH.head IH.not_head IH.view HC.refuter unit2 inhabit2
 atom_handler pair_atom_handler pair_handler.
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
 reduces_to nat n(observe_at x y z b)(result_at x y b).
Proof.
 unfold observe_at,motive_term,motive;eapply RC.closed_spine_reduce;
 [repeat constructor|reflexivity].
Qed.
Definition AtM x y z b:=napps(NClosed motive_term)[x;y;z;b].
Local Opaque motive_term.
Definition atom_case_type t:=close(npis atom_fields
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
Theorem atom_case_sorted t:Typed ε(atom_case_type t)(𝓤 5).
Proof.
 unfold atom_case_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=5));[apply IC.carrier_sorted|].
 eapply(tPi(a:=4)(b:=3));[apply IH.view_application;local_variable|].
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
Ltac result_beta :=
 apply DirectREval.RkEval.reduction_equiv;
 lazymatch goal with
 | |- reduces_to _ _ (app(app(app(app _ ?x)?y)?z)?b) _ =>
   let H:=fresh "ResultBeta" in pose proof(observe_beta x y z b) as H;
   cbv beta iota zeta delta [result_at RC.open_term Result suffix_fields Sort IH.NotSort IH.Holds
     IG.And IG.B napps npis fold_left fold_right fst snd
     NT.evaluate NT.update NT.extend option_map Nat.eqb] in H;
   unfold shift in H;
   repeat first [progress rewrite rename_application in H
     |progress rewrite rename_lift_closed in H |progress rewrite rename_comp in H];
   exact H
 end.
Theorem atom_case_equiv t:atom_case_type t =ᵝ atom_handler_type t.
Proof.
 unfold atom_case_type,atom_handler_type;expose_close.
 do 2(apply beta_pi;[apply beta_refl|]).
 result_beta.
Qed.
Theorem pair_atom_case_equiv t:pair_atom_case_type t =ᵝ pair_atom_handler_type t.
Proof.
 unfold pair_atom_case_type,pair_atom_handler_type;expose_close.
 do 2(apply beta_pi;[apply beta_refl|]).
 result_beta.
Qed.
Theorem pair_case_equiv:pair_case_type =ᵝ pair_handler_type.
Proof.
 unfold pair_case_type,pair_handler_type;expose_close.
 do 8(apply beta_pi;[apply beta_refl|]).
 do 2(apply beta_pi;[result_beta|]).
 result_beta.
Qed.
Theorem atom_case_typed t:Typed ε(atom_handler t)(atom_case_type t).
Proof. exact(tConv(atom_handler_typed t)(atom_case_sorted t)(beta_sym(atom_case_equiv t))). Qed.
Theorem pair_atom_case_typed t:Typed ε(pair_atom_handler t)(pair_atom_case_type t).
Proof. exact(tConv(pair_atom_handler_typed t)(pair_atom_case_sorted t)(beta_sym(pair_atom_case_equiv t))). Qed.
Theorem pair_case_typed:Typed ε pair_handler pair_case_type.
Proof. exact(tConv pair_handler_typed pair_case_sorted(beta_sym pair_case_equiv)). Qed.

(** Eliminate the literal Trace telescope using original application rules.
    Well-formedness is used here only for the native subject-reduction step;
    the final arbitrary-open consumer_application has no such premise. *)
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
 RC.open_term(npis GCT.fields(IG.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
 (index_env x y z b)eq_refl.
Theorem trace_body_beta {n}(x y z b:Term nat n):
 reduces_to nat n(GCT.trace_at x y z b)(trace_body_at x y z b).
Proof.
 change(reduces_to nat n(NB.apply_spine(lift_closed GCT.trace)[x;y;z;b])
   (trace_body_at x y z b)).
 unfold GCT.trace.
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
 Typed G p(GCT.trace_at x y z b)->
 Typed G(consume_at p)(observe_at x y z b).
Proof.
 intros W Hx Hy Hz Hb Hp.
 assert(HT:Typed G(trace_body_at x y z b)(𝓤 6)).
 { eapply subject_reduction';[exact(GCT.trace_application G x y z b Hx Hy Hz Hb)|exact W|apply trace_body_beta]. }
 pose proof(tConv Hp HT(DirectREval.RkEval.reduction_equiv _ _ (trace_body_beta x y z b)))as HP.
 unfold consume_at.
 eapply NB.named_spine_application with(fields:=GCT.fields)(e:=index_env x y z b)
 (body:=IG.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)).
 - unfold arguments,GCT.fields,IC.tags;cbn[map List.app].
   repeat(eapply NB.named_spine_cons;[reflexivity|
     lazymatch goal with
     | |- Typed _ (lift_closed motive_term) _ => exact(lift_closed_typed G _ _ motive_typed)
     | |- Typed _ (lift_closed(atom_handler ?t)) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (atom_case_typed t))as H;normalize_case H
     | |- Typed _ (lift_closed(pair_atom_handler ?t)) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (pair_atom_case_typed t))as H;normalize_case H
     | |- Typed _ (lift_closed pair_handler) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ pair_case_typed)as H;normalize_case H
     end|]).
   constructor.
 - exact(RC.open_term_evaluates
     (npis GCT.fields(IG.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
     (index_env x y z b)eq_refl).
 - reflexivity.
 - exact HP.
Qed.

(** The padded negative fold has full type rank seven. *)
Local Opaque GCT.trace.
Lemma shift_trace_at {n}(x y z b:Term nat n):
 shift(GCT.trace_at x y z b)=GCT.trace_at(shift x)(shift y)(shift z)(shift b).
Proof. unfold shift,GCT.trace_at;cbn[NB.apply_spine];rewrite!rename_application,rename_lift_closed;reflexivity. Qed.
Lemma trace_variable {n}(G:Ctx nat n)x y z b:
 Typed(G & GCT.trace_at x y z b)(var fzero)
 (GCT.trace_at(shift x)(shift y)(shift z)(shift b)).
Proof. rewrite <-shift_trace_at;exact(tV(G & GCT.trace_at x y z b)fzero). Qed.
Lemma trace_after_three {n}(G:Ctx nat n)(x y z b:Term nat n)
 (A:Term nat(S n))(B:Term nat(S(S n)))(D:Term nat(S(S(S n)))):
 Typed(G & GCT.trace_at x y z b & A & B & D)
   (var(fsucc(fsucc(fsucc fzero))))
   (GCT.trace_at(shift(shift(shift(shift x))))(shift(shift(shift(shift y))))
     (shift(shift(shift(shift z))))(shift(shift(shift(shift b))))).
Proof.
 apply TA.variable_at;
 cbn[Context.index Context.ctx_top Context.ctx_pred fin_match eq_rect];
 repeat rewrite shift_trace_at;reflexivity.
Qed.
Theorem consume_result_typed {n}(G:Ctx nat n)x y z b p:
 @wf nat RankSorts n G ->
 Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
 Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
 Typed G p(GCT.trace_at x y z b)->
 Typed G(consume_at p)(result_at x y b).
Proof.
 intros W Hx Hy Hz Hb Hp.
 eapply tConv.
 - exact(consume_observe_typed G x y z b p W Hx Hy Hz Hb Hp).
 - apply result_sorted;assumption.
 - apply DirectREval.RkEval.reduction_equiv,observe_beta.
Qed.
Definition consumer_args := [NClosed motive_term] ++
 map(fun t=>NClosed(atom_handler t))IC.tags ++
 map(fun t=>NClosed(pair_atom_handler t))IC.tags ++ [NClosed pair_handler].
Definition consumer_fields := IG.indices ++ [(4,GCT.Trace(NVar 0)(NVar 1)(NVar 2)(NVar 3))].
Definition consumer_body := napps(NVar 4)consumer_args.
Definition consumer_type := close(npis consumer_fields(Result(NVar 0)(NVar 1)(NVar 3)))eq_refl.
Definition consumer := close(nlams consumer_fields consumer_body)eq_refl.
Theorem consumer_type_sorted:Typed ε consumer_type(𝓤 7).
Proof.
 unfold consumer_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=7));[apply IC.carrier_sorted|].
 eapply(tPi(a:=2)(b:=7));[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply(tPi(a:=4)(b:=7));[apply IG.zip_application;local_variable|].
 eapply(tPi(a:=1)(b:=7));[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 eapply(tPi(a:=6)(b:=3));[apply GCT.trace_application;local_variable|].
 apply result_sorted;[context_wf|local_variable|local_variable|local_variable].
Qed.
Theorem consumer_typed:Typed ε consumer consumer_type.
Proof.
 unfold consumer,consumer_type;expose_close;rewrite?lift_closed_zero.
 eapply tLam;[apply IC.carrier_sorted|].
 eapply tLam;[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply tLam;[apply IG.zip_application;local_variable|].
 eapply tLam;[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 eapply tLam;[apply GCT.trace_application;local_variable|].
 eapply(consume_result_typed _
   (var(fsucc(fsucc(fsucc(fsucc fzero)))))
   (var(fsucc(fsucc(fsucc fzero))))(var(fsucc(fsucc fzero)))
   (var(fsucc fzero))(var fzero)).
 - eapply wf_cons;[|apply GCT.trace_application;local_variable].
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

Definition consumer_at {n} (x y z b p : Term nat n) :=
  NB.apply_spine (lift_closed consumer) [x;y;z;b;p].
Theorem consumer_application {n} (G : Ctx nat n) x y z b p :
  Typed G x (lift_closed IC.carrier) -> Typed G y (lift_closed IC.carrier) ->
  Typed G z (CMP.zip_at x y) -> Typed G b (lift_closed GT.boolean) ->
  Typed G p (GCT.trace_at x y z b) ->
  Typed G (consumer_at x y z b p) (result_at x y b).
Proof.
  intros Hx Hy Hz Hb Hp; unfold consumer_at.
  eapply NB.named_spine_application with (fields:=consumer_fields) (e:=fun _=>None)
    (body:=Result (NVar 0) (NVar 1) (NVar 3)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hx|].
    eapply NB.named_spine_cons; [reflexivity|exact Hy|].
    eapply NB.named_spine_cons; [reflexivity|exact Hz|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hp|constructor].
  - exact (NT.evaluate_close (npis consumer_fields
      (Result (NVar 0) (NVar 1) (NVar 3))) eq_refl n (fun _=>None)).
  - reflexivity.
  - exact(lift_closed_typed G _ _ consumer_typed).
Qed.

Definition motive_at {n} : Term nat n := lift_closed motive_term.
Definition fold_arguments {n} : list (Term nat n) := [motive_at] ++
  map (fun t => lift_closed (atom_handler t)) IC.tags ++
  map (fun t => lift_closed (pair_atom_handler t)) IC.tags ++ [lift_closed pair_handler].
Definition fold_at {n} (p : Term nat n) := NB.apply_spine p fold_arguments.
Theorem consumer_beta {n} (x y z b p : Term nat n) :
  reduces_to nat n (consumer_at x y z b p) (fold_at p).
Proof.
  unfold consumer_at,consumer; eapply RC.closed_spine_reduce;
    [repeat constructor|reflexivity].
Qed.





(** Drop only the inhabited padding; the Boolean suffix stays explicit. *)
Definition suffix_at {n}(x y z b tr h nh k:Term nat n) :=
  NB.apply_spine(lift_closed consumer)[x;y;z;b;tr;lift_closed inhabit2;h;nh;k].
Theorem suffix_application {n}(G:Ctx nat n)x y z b tr h nh k :
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G tr(GCT.trace_at x y z b)->Typed G h(IH.IsSort x)->
  Typed G nh(IH.IsNotSort y)->Typed G k(lift_closed GT.boolean)->
  Typed G(suffix_at x y z b tr h nh k)
    (Arrow(EG.holds_at(CMP.conjunction_at b k))(lift_closed Bottom)).
Proof.
 intros Hx Hy Hz Hb Htr Hh Hnh Hk; unfold suffix_at.
 eapply NB.named_spine_application with
   (fields:=consumer_fields++[(90,NClosed unit2);(91,Sort(NVar 0));
     (92,IH.NotSort(NVar 1));(93,IG.B)])(e:=fun _=>None)
   (body:=nArrow(IH.Holds(IG.And(NVar 3)(NVar 93)))(NClosed Bottom)).
 - eapply NB.named_spine_cons;[reflexivity|exact Hx|].
   eapply NB.named_spine_cons;[reflexivity|exact Hy|].
   eapply NB.named_spine_cons;[reflexivity|exact Hz|].
   eapply NB.named_spine_cons;[reflexivity|exact Hb|].
   eapply NB.named_spine_cons;[reflexivity|exact Htr|].
   eapply NB.named_spine_cons;[reflexivity|exact(lift_closed_typed G _ _ inhabit2_typed)|].
   eapply NB.named_spine_cons;[reflexivity|exact Hh|].
   eapply NB.named_spine_cons;[reflexivity|exact Hnh|].
   eapply NB.named_spine_cons;[reflexivity|exact Hk|constructor].
 - exact(NT.evaluate_close(npis consumer_fields(Result(NVar 0)(NVar 1)(NVar 3)))eq_refl n(fun _=>None)).
 - reflexivity.
 - exact(lift_closed_typed G _ _ consumer_typed).
Qed.
Theorem reject_suffix {n}(G:Ctx nat n)x y z b tr h nh k p :
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G tr(GCT.trace_at x y z b)->Typed G h(IH.IsSort x)->
  Typed G nh(IH.IsNotSort y)->Typed G k(lift_closed GT.boolean)->
  Typed G p(EG.holds_at(CMP.conjunction_at b k))->
  Typed G(app(suffix_at x y z b tr h nh k)p)(lift_closed Bottom).
Proof.
 intros Hx Hy Hz Hb Htr Hh Hnh Hk Hp; eapply arrow_application;
 [apply suffix_application;assumption|exact Hp].
Qed.
Definition reject_at {n}(x y z b tr h nh p:Term nat n) :=
  app(suffix_at x y z b tr h nh (lift_closed(GT.point true)))p.
Theorem reject_application {n}(G:Ctx nat n)x y z b tr h nh p :
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G tr(GCT.trace_at x y z b)->Typed G h(IH.IsSort x)->
  Typed G nh(IH.IsNotSort y)->Typed G p(EG.holds_at b)->
  Typed G(reject_at x y z b tr h nh p)(lift_closed Bottom).
Proof.
 intros Hx Hy Hz Hb Htr Hh Hnh Hp; unfold reject_at.
 apply reject_suffix;try assumption.
 - exact(lift_closed_typed G _ _ (GT.point_typed true)).
 - eapply tConv;[exact Hp| |symmetry;apply HC.holds_right_unit].
   apply IH.holds_application,IG.conjunction_application;
     [exact Hb|exact(lift_closed_typed G _ _ (GT.point_typed true))].
Qed.

(** One closed rank-seven-type refuter; arbitrary-open use needs no wf premise. *)
Definition refute_result x y b := nArrow(Sort x)
  (nArrow(IH.NotSort y)(nArrow(IH.Holds b)(NClosed Bottom))).
Definition refute_fields := consumer_fields++
  [(11,Sort(NVar 0));(12,IH.NotSort(NVar 1));(13,IH.Holds(NVar 3))].
Definition refute_body := napps(NClosed consumer)
  [NVar 0;NVar 1;NVar 2;NVar 3;NVar 4;NClosed inhabit2;
   NVar 11;NVar 12;NClosed(GT.point true);NVar 13].
Definition refuter_type := close(npis consumer_fields
  (refute_result(NVar 0)(NVar 1)(NVar 3)))eq_refl.
Definition refuter := close(nlams refute_fields refute_body)eq_refl.
Theorem refuter_type_sorted : Typed ε refuter_type(𝓤 7).
Proof.
 unfold refuter_type;expose_close;rewrite?lift_closed_zero.
 eapply(tPi(a:=2)(b:=7));[apply IC.carrier_sorted|].
 eapply(tPi(a:=2)(b:=7));[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply(tPi(a:=4)(b:=7));[apply IG.zip_application;local_variable|].
 eapply(tPi(a:=1)(b:=7));[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 eapply(tPi(a:=6)(b:=2));[apply GCT.trace_application;local_variable|].
 eapply(tPi(a:=1)(b:=2));[apply IH.IsSort_sorted;local_variable|].
 eapply(tPi(a:=1)(b:=2));[apply IH.IsNotSort_sorted;local_variable|].
 eapply(tPi(a:=1)(b:=1));[apply IH.holds_application;local_variable|].
 exact(lift_closed_typed _ _ _ (ltac:(RkCheck.certify_with 64):Typed ε Bottom(𝓤 1))).
Qed.
Theorem refuter_typed : Typed ε refuter refuter_type.
Proof.
 unfold refuter,refuter_type;expose_close;rewrite?lift_closed_zero.
 eapply tLam;[apply IC.carrier_sorted|].
 eapply tLam;[exact(lift_closed_typed _ _ _ IC.carrier_sorted)|].
 eapply tLam;[apply IG.zip_application;local_variable|].
 eapply tLam;[exact(lift_closed_typed _ _ _ GT.boolean_sorted)|].
 eapply tLam;[apply GCT.trace_application;local_variable|].
 eapply tLam;[apply IH.IsSort_sorted;local_variable|].
 eapply tLam;[apply IH.IsNotSort_sorted;local_variable|].
 eapply tLam;[apply IH.holds_application;local_variable|].
 eapply (reject_application _
   (var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))))))
   (var(fsucc(fsucc(fsucc(fsucc(fsucc(fsucc fzero)))))))
   (var(fsucc(fsucc(fsucc(fsucc(fsucc fzero))))))
   (var(fsucc(fsucc(fsucc(fsucc fzero)))))
   (var(fsucc(fsucc(fsucc fzero))))
   (var(fsucc(fsucc fzero)))(var(fsucc fzero))(var fzero)).
 - local_variable.
 - local_variable.
 - local_variable.
 - local_variable.
 - exact(trace_after_three _ (var(fsucc(fsucc(fsucc fzero))))
     (var(fsucc(fsucc fzero)))(var(fsucc fzero))(var fzero) _ _ _).
 - local_variable.
 - local_variable.
 - local_variable.
Qed.
Definition refute_at {n}(x y z b tr:Term nat n):=
  NB.apply_spine(lift_closed refuter)[x;y;z;b;tr].
Theorem refute_application {n}(G:Ctx nat n)x y z b tr :
  Typed G x(lift_closed IC.carrier)->Typed G y(lift_closed IC.carrier)->
  Typed G z(CMP.zip_at x y)->Typed G b(lift_closed GT.boolean)->
  Typed G tr(GCT.trace_at x y z b)->
  Typed G(refute_at x y z b tr)
    (Arrow(IH.IsSort x)(Arrow(IH.IsNotSort y)(Arrow(EG.holds_at b)(lift_closed Bottom)))).
Proof.
 intros Hx Hy Hz Hb Htr;unfold refute_at.
 eapply NB.named_spine_application with(fields:=consumer_fields)(e:=fun _=>None)
   (body:=refute_result(NVar 0)(NVar 1)(NVar 3)).
 - eapply NB.named_spine_cons;[reflexivity|exact Hx|].
   eapply NB.named_spine_cons;[reflexivity|exact Hy|].
   eapply NB.named_spine_cons;[reflexivity|exact Hz|].
   eapply NB.named_spine_cons;[reflexivity|exact Hb|].
   eapply NB.named_spine_cons;[reflexivity|exact Htr|constructor].
 - exact(NT.evaluate_close(npis consumer_fields
     (refute_result(NVar 0)(NVar 1)(NVar 3)))eq_refl n(fun _=>None)).
 - reflexivity.
 - exact(lift_closed_typed G _ _ refuter_typed).
Qed.
Theorem refute_beta {n}(x y z b tr h nh p:Term nat n):
  reduces_to nat n(NB.apply_spine(lift_closed refuter)[x;y;z;b;tr;h;nh;p])
    (reject_at x y z b tr h nh p).
Proof.
 unfold refuter; eapply RC.closed_spine_reduce;[repeat constructor|reflexivity].
Qed.

End GuardedHeadComparison.
