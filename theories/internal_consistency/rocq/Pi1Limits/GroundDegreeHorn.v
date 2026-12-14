(** Original PTS typing of all nineteen emitted Horn handlers at arbitrary
    carrier size, including their alternating selector and admission binders. *)
From Stdlib Require Import Arith.PeanoNat Lists.List Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRKernel DirectRStructural DirectRLogic
 DirectRFiniteTables DirectRFiniteObservations DirectRFiniteCertificates.
From Interpretation_of_R.functional Require Import DirectRCodes.
From Pi1Limits Require Import GroundDegreeObservation GroundDegreeObservationSize GroundDegreeSplit.
Import ListNotations Codes Core Structural FiniteObservations FiniteCertificates.
Unset Implicit Arguments.

Definition predicate_at {k} q := app (@lift_closed (S k) (predicate q)) V0.
Definition pair_env {k} i (rho:nat->Term nat k) :=under(4+i)(under i rho).
Definition pair_ctx {k} q (G:Ctx nat k):=G & selector_type q & predicate_at q.
Lemma selector_variable {k} (G:Ctx nat k) q : Typed(G & selector_type q)V0(selector_type q).
Proof. pose proof (tV (G & selector_type q) fzero) as w.
 change (Typed (G & selector_type q) V0 (rename fsucc (selector_type q))) in w;now rewrite rename_selector_type in w. Qed.
Lemma extend_wires {k} (G:Ctx nat k) q rho pre i : 0<q ->i<4 ->
 ~In i pre ->wires G q rho pre ->wires(pair_ctx q G)q(pair_env i rho)(i::pre).
Proof.
 intros pos small fresh live j [<-|old].
 - split;[exact small|]. unfold pair_env,under,pair_ctx.
   assert(e:(i=?4+i)=false) by(apply Nat.eqb_neq;lia).
   rewrite e,!Nat.eqb_refl.
   pose proof(weakening RankSorts _ _ (predicate_at q)(selector_variable G q)) as tv.
   unfold shift at 2 in tv;rewrite rename_selector_type in tv;split;[exact tv|].
   pose proof(tV(G & selector_type q & predicate_at q)fzero)as admitted.
   change (Typed (G & selector_type q & predicate_at q) V0 (shift (predicate_at q))) in admitted.
   unfold predicate_at,shift in admitted;rewrite rename_application,rename_lift_closed in admitted.
   exact(tConv admitted (delta_formation _ q _ pos tv)(predicate_beta q _)).
 - destruct(live j old)as [sm [row guard]].
   assert(neq:i<>j) by (intro id;apply fresh;now rewrite id).
   unfold pair_env,under,pair_ctx;repeat match goal with
    |-context[?a=? ?b]=>assert((a=?b)=false) as ne by(apply Nat.eqb_neq;lia);rewrite ne;clear ne end.
   split;[assumption|split].
   + pose proof(weakening RankSorts _ _ (selector_type q) row) as r1.
     pose proof(weakening RankSorts _ _ (predicate_at q) r1) as r2.
     unfold shift in r2;now rewrite !rename_selector_type in r2.
   + pose proof(weakening RankSorts _ _ (selector_type q) guard) as r1.
     pose proof(weakening RankSorts _ _ (predicate_at q) r1) as r2.
     unfold shift in r2;now rewrite !rename_delta in r2.
Qed.
Fixpoint telescope {k} q todo (rho:nat->Term nat k) (B:expr) : Term nat k :=
 match todo with []=>scoped rho B |i::rest =>
 Π (selector_type q) (Π (predicate_at q) (telescope q rest (pair_env i rho) B)) end.
Definition statement c H := telescope (S c)(indices(arity H))(fun _=>Bottom)
 (body(S c)H(map name(indices(arity H)))).
Lemma abstract {k} (G:Ctx nat k) q todo rho t B pre :
 0<q ->wires G q rho pre ->NoDup todo -> (forall i,In i todo -> i<4 /\ ~In i pre) ->
 (forall m (D:Ctx nat m) eta,wires D q eta (todo++pre)-> Typed D(scoped eta t)(scoped eta B)) ->
 Typed G(scoped rho(fold_right(fun i b=>lambda i(carrier q)(lambda(4+i)(call(data q 5)(name i))b)) t todo))
       (telescope q todo rho B).
Proof.
 intros pos;revert k G rho pre;induction todo as [|i rest ih];intros k G rho pre live nd dis body.
 - exact(body k G rho live).
 - inversion nd as [|? ? fresh distinct];subst. destruct(dis i (or_introl eq_refl))as [small absent].
   cbn [fold_right scoped telescope];unfold carrier;cbn [scoped];unfold lift_closed at 1;rewrite rename_selector_type.
   eapply(tLam(selector_type_formation q G)).
   cbn [scoped];rewrite Nat.eqb_refl.
   eapply(tLam(predicate_application _ q _ pos (selector_variable G q))).
   apply(ih _ (pair_ctx q G) (pair_env i rho) (i::pre)).
   + apply extend_wires;assumption.
   + exact distinct.
   + intros j inside;destruct(dis j (or_intror inside))as [sm out];split;[assumption|intros [id|bad];[subst;contradiction|contradiction]].
   + intros m D eta now_live;apply body. intros j membership;apply now_live.
     apply in_app_iff in membership as [[eq|contains]|old];apply in_app_iff;
     [right;now left|now left|right;now right].
Qed.
Theorem typed c H : In H laws -> Typed ε(finish(horn_term(S c)H))(statement c H).
Proof.
 intro law;unfold statement,finish,horn_term,guard_lams;apply (abstract _ _ _ _ _ _ []);[lia|intros j it;contradiction|apply seq_NoDup| |].
 - intros j it;unfold indices in it;apply in_seq in it;pose proof(law_shape _ law);split;[lia|tauto].
 - intros k G rho live;apply(enumerate c H (indices(arity H)) law [] k G rho).
   + unfold indices;rewrite length_seq;reflexivity.
   + constructor.
   + now rewrite app_nil_r in live.
Qed.
Print Assumptions typed.
