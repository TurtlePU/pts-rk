(** Derive low Boolean generation and evaluator observation from an actual
    source-indexed comparison trace. Output guards are not trace fields. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Inversions Preservation AbstractRewriting Reduction.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables InternalExecutionGraph BranchingCarrierValidity LowValidityRankPilot
  ResourceComparisonOperations NamedTemplates NamedBeta RepresentedCheckerClauses HeadConversionCheck ResourceComparisonGuardMethods.
Import ListNotations.
Module ResourceComparisonGuards.
Import CommonCodes Core Structural.
Module O := ResourceComparisonOperations.ResourceComparisonOperations.
Module GT := GuardedTables.GuardedTables.
Module EG := InternalExecutionGraph.InternalExecutionGraph.
Module V := BranchingCarrierValidity.BranchingCarrierValidity.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Module IC := InternalCarrier.InternalCarrier.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.
Import ResourceComparisonGuardMethods.ResourceComparisonGuardMethods.
Definition guard_type := close(npis args(O.Can2(NVar 3)))eq_refl.
Definition guard_arguments := [NClosed motive_term]++
 map(fun t=>NClosed(atom_handler t))IC.tags++
 map(fun t=>NClosed(pair_atom_handler t))IC.tags++[NClosed pair_handler].
Definition guard := close(nlams args
 (NApp(napps(NVar 4)guard_arguments)(NClosed L.star3)))eq_refl.
Definition type_template trace := npis(args_from trace)(O.Can2(NVar 3)).
Definition open_guard_type : Term nat 1 :=
 match assemble(type_template(NVar 90))[90] with Some t=>t|None=>𝓤 0 end.
Lemma open_guard_type_sorted : Typed(ε & O.trace_type)open_guard_type(𝓤 9).
Proof. RkCheck.certify_with 1024. Qed.
Local Opaque O.trace.
Theorem guard_type_sorted : Typed ε guard_type(𝓤 9).
Proof.
 pose proof(Typing.substitution_lemma RankSorts O.trace O.trace_type
   open_guard_type(𝓤 9)open_guard_type_sorted O.trace_sorted)as H.
 assert(E:NT.evaluate(type_template(NVar 90))(NT.singleton 90 O.trace)=
   Some(subst open_guard_type O.trace)).
 { apply NT.evaluate_subst;reflexivity. }
 assert(F:NT.evaluate(type_template(NVar 90))(NT.singleton 90 O.trace)=Some guard_type).
 { rewrite (NT.evaluate_ext _ _ (NT.singleton 90 O.trace)
     (NT.update(NT.names [])90(lift_closed O.trace))).
   - rewrite <- NT.evaluate_substitute_named;apply NT.close_evaluate.
   - intro x;unfold NT.singleton,NT.update,NT.names.
     rewrite lift_closed_zero;destruct(Nat.eqb x 90);reflexivity. }
 pose proof(f_equal(fun v:option(Term nat 0)=>match v with Some t=>t|None=>𝓤 0 end)
   (eq_trans(eq_sym E)F))as K.
 exact(eq_rect _ (fun t=>Typed ε t(𝓤 9)) H _ K).
Qed.
Local Transparent O.trace.
Lemma closed_evaluation t ok u :
 NT.evaluate t(fun _=>None)=Some u -> close t ok=u.
Proof.
 intro H;pose proof(NT.evaluate_close t ok 0(fun _=>None))as K.
 rewrite lift_closed_zero in K;congruence.
Qed.
Ltac expose_close := repeat match goal with
 | |- context[close ?t ?ok] => rewrite(closed_evaluation t ok _ eq_refl)
 end.
Ltac peel_lambda W HT :=
 lazymatch goal with
 | |- Typed ?G (lam ?D ?t)(Π ?D ?B) =>
   let a:=fresh"a"in let b:=fresh"b"in let c:=fresh"c"in
   let HR:=fresh"HR"in let HA:=fresh"HA"in let HB:=fresh"HB"in let K:=fresh"K"in
   destruct(Π_inversion RankSorts _ _ _ HT)as[a[b[c[HR[HA[HB K]]]]]];
   eapply tLam;[exact HA|];
   let W':=fresh"W"in assert(W':@wf nat RankSorts _ (G & D))by(eapply wf_cons;[exact W|exact HA]);
   let last:=ident:(LastFormation)in try clear last;pose proof HA as last;
   clear W HT;rename W' into W;rename HB into HT
 end.
Definition trace_at {n}(x y z b:Term nat n) := NB.apply_spine(lift_closed O.trace)[x;y;z;b].
Definition index_env {n}(x y z b:Term nat n) :=
 NT.update(NT.update(NT.update(NT.update(fun _=>None)0 x)1 y)2 z)3 b.
Definition trace_body_at {n}(x y z b:Term nat n) :=
 RC.open_term(npis O.fields(O.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)))(index_env x y z b)eq_refl.
Lemma trace_body_beta {n}(x y z b:Term nat n):trace_at x y z b ↠ᵝ trace_body_at x y z b.
Proof. unfold trace_at,O.trace;eapply RC.closed_spine_reduce;[repeat constructor|reflexivity]. Qed.
Definition observe_at {n}(x y z b:Term nat n) := NB.apply_spine(lift_closed motive_term)[x;y;z;b].
Definition can_at {n}(b:Term nat n) := app(lift_closed(GT.can 2))b.
Lemma observe_beta {n}(x y z b:Term nat n):
 observe_at x y z b ↠ᵝ Arrow(lift_closed L.unit3)(can_at b).
Proof. unfold observe_at,motive_term,guard_motive;eapply RC.closed_spine_reduce;[repeat constructor|reflexivity]. Qed.
Definition arguments {n}:list(Term nat n) := [lift_closed motive_term]++
 map(fun t=>lift_closed(atom_handler t))IC.tags++
 map(fun t=>lift_closed(pair_atom_handler t))IC.tags++[lift_closed pair_handler].
Definition consume_at {n}(p:Term nat n) :=
 app(NB.apply_spine p arguments)(lift_closed L.star3).
Lemma lifted_evaluation {n}t ok u:
 @NT.evaluate n t(fun _=>None)=Some u->lift_closed(close t ok)=u.
Proof. intro H;pose proof(NT.evaluate_close t ok n(fun _=>None))as K;congruence. Qed.
Ltac normalize_case H :=
 unfold atom_type,pair_atom_type,pair_type in H;
 repeat match type of H with
 |context[@lift_closed ?n(close ?t ?ok)]=>rewrite(@lifted_evaluation n t ok _ eq_refl)in H
 end;
 repeat progress rewrite <-lift_closed_shift;exact H.
Local Opaque O.trace motive_term atom_handler pair_atom_handler pair_handler.
Theorem consume_typed {n}(G:Ctx nat n)x y z b p r:
 @wf nat RankSorts n G -> Typed G(trace_at x y z b)(𝓤 r) ->
 Typed G b(lift_closed GT.boolean) -> Typed G p(trace_at x y z b) ->
 Typed G(consume_at p)(can_at b).
Proof.
 intros W HT Hb Hp.
 assert(HS:Typed G(trace_body_at x y z b)(𝓤 r)).
 { eapply subject_reduction';[exact HT|exact W|apply trace_body_beta]. }
 pose proof(tConv Hp HS(DirectREval.RkEval.reduction_equiv _ _ (trace_body_beta x y z b)))as HP.
 assert(HF:Typed G(NB.apply_spine p arguments)(observe_at x y z b)).
 { eapply NB.named_spine_application with(fields:=O.fields)(e:=index_env x y z b)
    (body:=O.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)).
   - unfold arguments,O.fields,IC.tags;cbn[map List.app].
     repeat(eapply NB.named_spine_cons;[reflexivity|
      lazymatch goal with
      | |- Typed _ (lift_closed motive_term) _ => exact(lift_closed_typed G _ _ motive_typed)
      | |- Typed _ (lift_closed(atom_handler ?t)) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (atom_typed t))as H;normalize_case H
      | |- Typed _ (lift_closed(pair_atom_handler ?t)) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ (pair_atom_typed t))as H;normalize_case H
      | |- Typed _ (lift_closed pair_handler) _ => let H:=fresh"Case"in pose proof(lift_closed_typed G _ _ pair_typed)as H;normalize_case H
      end|]);constructor.
   - exact(RC.open_term_evaluates(npis O.fields(O.At(NVar 0)(NVar 1)(NVar 2)(NVar 3)))
       (index_env x y z b)eq_refl).
   - reflexivity.
   - exact HP. }
 assert(HC:Typed G(can_at b)(𝓤 3)).
 { unfold can_at;eapply arrow_application;[exact(lift_closed_typed G _ _ GT.can_two_sorted)|exact Hb]. }
 assert(HL:Typed G(Arrow(lift_closed L.unit3)(can_at b))(𝓤 4)).
 { unfold Arrow;apply(tPi(a:=3)(b:=3));[exact(lift_closed_typed G _ _ L.unit3_sorted)|exact(weakening RankSorts _ _ _ HC)]. }
 unfold consume_at;eapply arrow_application.
 - eapply tConv;[exact HF|exact HL|apply DirectREval.RkEval.reduction_equiv,observe_beta].
 - exact(lift_closed_typed G _ _ L.star3_typed).
Qed.
Lemma variable_at {n}(G:Ctx nat n)i A:G!!i=A->Typed G(var i)A.
Proof. intro H;rewrite <-H;apply tV. Qed.
Lemma rename_closed_any {n}(rho:Fin 0->Fin n)t:rename rho t=lift_closed t.
Proof. unfold lift_closed;apply rename_ext;intro i;exact(match i with end). Qed.
Ltac local_variable := eapply variable_at;cbn[Context.index];unfold shift;
 repeat first[progress rewrite rename_application|progress rewrite rename_comp|
 progress rewrite rename_lift_closed|progress rewrite rename_closed_any];reflexivity.
Lemma shift_trace_at {n}(x y z b:Term nat n):
 shift(trace_at x y z b)=trace_at(shift x)(shift y)(shift z)(shift b).
Proof. unfold shift,trace_at;cbn[NB.apply_spine];rewrite!rename_application,rename_lift_closed;reflexivity. Qed.
Lemma trace_variable {n}(G:Ctx nat n)x y z b:
 Typed(G & trace_at x y z b)(var fzero)
 (trace_at(shift x)(shift y)(shift z)(shift b)).
Proof. rewrite <-shift_trace_at;exact(tV(G & trace_at x y z b)fzero). Qed.
Theorem guard_typed : Typed ε guard guard_type.
Proof.
 pose proof guard_type_sorted as HT;assert(W:@wf nat RankSorts 0 ε)by constructor.
 unfold guard,guard_type in *;expose_close;rewrite?lift_closed_zero.
 repeat match type of HT with|context[close ?t ?ok]=>rewrite(closed_evaluation t ok _ eq_refl)in HT end.
 rewrite?lift_closed_zero in HT.
 do 5(peel_lambda W HT).
 eapply(consume_typed _ (var(fsucc(fsucc(fsucc(fsucc fzero)))))
   (var(fsucc(fsucc(fsucc fzero))))(var(fsucc(fsucc fzero)))
   (var(fsucc fzero))(var fzero) _).
 - exact W.
 - lazymatch type of LastFormation with @typ nat RankSorts _ _ ?D _ =>
   pose proof(weakening RankSorts _ _ D LastFormation)as H end.
   unfold shift in H;rewrite!rename_application,rename_lift_closed in H;exact H.
 - local_variable.
 - exact(trace_variable _ (var(fsucc(fsucc(fsucc fzero))))
     (var(fsucc(fsucc fzero)))(var(fsucc fzero))(var fzero)).
Qed.
End ResourceComparisonGuards.
Print Assumptions ResourceComparisonGuards.guard_typed.
