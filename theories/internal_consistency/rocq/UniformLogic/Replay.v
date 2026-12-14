(** Replay Hw's chronological certificate. Axiom obligations are attached
    to the contexts at which the last line actually reaches those axioms. *)
From Stdlib Require Import List Bool.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert.
From UniformLogic Require Import Branch.
Import ListNotations FirstOrder FunctionalSyntax.
Module P := Hw.Hilbert.

Definition requirement := forall n, (nat -> term n) -> list (formula n) -> Prop.
Definition unavailable : requirement := fun _ _ _ => False.
Definition extend (I : scheme) {n} (G : list (formula n)) :=
 domain I (variable fzero) :: map (frename fsucc) G.
Definition line_cost {tag} (I : scheme) (prev : list requirement) (l : P.line tag) : requirement :=
 match P.reason l with
 | P.Ax _ => fun n env G => derives G (translate I env (P.claim l))
 | P.MP i j => fun n env G =>
     nth i prev unavailable n env G /\ nth j prev unavailable n env G
 | P.Gen i => fun n env G => nth i prev unavailable (S n) (bind env) (extend I G)
 end.
Definition append_cost {tag} I prev (l : P.line tag) := prev ++ [line_cost I prev l].
Definition needed {tag} I (cert : P.proof_data tag) :=
 nth (length cert - 1) (fold_left (append_cost I) cert []) unavailable.
Definition supplies I p (r : requirement) := forall n env G,
 r n env G -> derives G (translate I env p).

Lemma lookup I ps rs i p (known : Forall2 (supplies I) ps rs) :
 nth_error ps i = Some p -> supplies I p (nth i rs unavailable).
Proof.
 revert i; induction known; intros [|i] found; cbn in *; try discriminate.
 - inversion found; now subst.
 - now apply IHknown.
Qed.

Lemma line_ok {tag} (af : tag -> option H.formula) I ps rs (l : P.line tag) :
 Forall2 (supplies I) ps rs -> P.check_line af ps l = true ->
 supplies I (P.claim l) (line_cost I rs l).
Proof.
 intros old; destruct l as [c [a|i j|i]]; cbn [P.check_line P.claim P.reason].
 - intros _ n env G paid; exact paid.
 - destruct (nth_error ps i) as [f|] eqn:ei; try discriminate.
   destruct f; try discriminate. destruct (nth_error ps j) as [p|] eqn:ej; try discriminate.
   intro ok; apply andb_true_iff in ok as [hp hq].
   apply H.formula_eqb_eq in hp,hq; subst p c.
   intros n env G [di dj]; eapply implication_elim.
   + exact (lookup _ _ _ i _ old ei n env G di).
   + exact (lookup _ _ _ j _ old ej n env G dj).
 - destruct (nth_error ps i) as [p|] eqn:ei; try discriminate.
   intro ok; apply H.formula_eqb_eq in ok; subst c.
   intros n env G di; apply universal_intro, implication_intro.
   exact (lookup _ _ _ i _ old ei (S n) (bind env) (extend I G) di).
Qed.
Lemma history {tag} (af : tag -> option H.formula) I (cert : P.proof_data tag) ps rs :
 Forall2 (supplies I) ps rs -> P.check_lines af ps cert = true ->
 Forall2 (supplies I) (ps ++ map P.claim cert) (fold_left (append_cost I) cert rs).
Proof.
 revert ps rs; induction cert as [|l cert IH]; intros ps rs old checks.
 - now rewrite app_nil_r.
 - cbn [P.check_lines] in checks; apply andb_true_iff in checks as [step tail].
   cbn [fold_left map]. replace (ps ++ P.claim l :: map P.claim cert) with
    ((ps ++ [P.claim l]) ++ map P.claim cert) by now rewrite <- app_assoc.
   apply IH; [|exact tail]. apply Forall2_app; [exact old|].
   constructor; [exact (line_ok af I ps rs l old step)|constructor].
Qed.
Theorem from_lines {tag} (af : tag -> option H.formula) I cert p
 (accepted : P.check af cert p = true) : supplies I p (needed I cert).
Proof.
 unfold P.check in accepted; apply andb_true_iff in accepted as [steps last].
 unfold P.last_claim in last.
 destruct (nth_error (map P.claim cert) (length cert-1)) as [q|] eqn:final; try discriminate.
 apply H.formula_eqb_eq in last; subst q.
 exact (lookup _ _ _ _ _ (history af I cert [] [] (Forall2_nil _) steps) final).
Qed.
Theorem checked {tag} (af : tag -> option H.formula) s l r cert p n (env : nat -> term n) G
 (accepted : P.check af cert p = true)
 (left : needed l cert n env (guard s n :: G))
 (right : needed r cert n env (neg (guard s n) :: G)) :
 derives G (translate (mix s l r) env p).
Proof.
 apply merge.
 - exact (from_lines af l cert p accepted n env _ left).
 - exact (from_lines af r cert p accepted n env _ right).
Qed.

(** For theorem transport, an axiom need only hold after extending the
    specified initial valuation by admitted fresh variables. *)
Section Reach.
Context (I : scheme) {n} (env : nat -> term n) (G : list (formula n)).
Inductive reached : forall m, (nat -> term m) -> list (formula m) -> Prop :=
| seed : reached n env G
| binder m (rho : nat -> term m) D : reached m rho D ->
    reached (S m) (bind rho) (extend I D).
End Reach.
Definition axioms {tag} (af : tag -> option H.formula) I {n} (env : nat -> term n) G :=
 forall a p, af a = Some p -> forall m rho D, reached I env G m rho D ->
 derives D (translate I rho p).
Lemma theorem_at {tag} (af : tag -> option H.formula) I {n} (env : nat -> term n) G
 (realize : axioms af I env G) p (proof : P.derives af p) :
 forall m rho D, reached I env G m rho D -> derives D (translate I rho p).
Proof.
 induction proof as [a p ax|p q imp ip arg ia|p child ih]; intros m rho D context.
 - exact (realize a p ax m rho D context).
 - eapply implication_elim; [exact (ip _ _ _ context)|exact (ia _ _ _ context)].
 - apply universal_intro, implication_intro; exact (ih _ _ _ (binder _ _ _ _ _ _ context)).
Qed.
Theorem theoremhood {tag} (af : tag -> option H.formula) s l r p n (env : nat -> term n) G
 (proof : P.derives af p) (L : axioms af l env (guard s n :: G))
 (R : axioms af r env (neg (guard s n) :: G)) : derives G (translate (mix s l r) env p).
Proof.
 apply merge; [exact (theorem_at af l env _ L p proof _ _ _ (seed _ _ _))|
 exact (theorem_at af r env _ R p proof _ _ _ (seed _ _ _))].
Qed.
Print Assumptions checked.
Print Assumptions theoremhood.
