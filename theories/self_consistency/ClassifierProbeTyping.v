(** A typed probe supplies the argument of the product it eliminates.
    Ordinary beta steps recover their arguments' types from the applied
    source term. Captured environments remain genuine typed substitutions. *)
From Stdlib Require Import Lists.List Lia.
From Equations Require Import Equations.
From PTSrk Require Import AbstractRewriting Syntax Context Typing Reduction Ranks Inversions Congruence DefEq Preservation.
From PTSrk.NormalizationComplexity Require Import Morphisms SortBounds RedexRanks.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import ClassifierProbeMachine ClassifierProbeReplay.
Module ClassifierProbeTyping.
Import ClassifierProbeMachine.ClassifierProbeMachine ClassifierProbeReplay.ClassifierProbeReplay.
Local Notation typed G t A := (@typ nat RankSorts _ G t A).
Fixpoint environments {n} (D:Ctx nat n) (c:closure n):Prop:=
 match c with free _=>True|pack G t e=>TypedSub G D (fun i=>read (e i)) /\ forall i,environments D (e i) end.
Definition all_env {n} (D:Ctx nat n) (s:state n):=
 environments D (focus s) /\ Forall (environments D) (pending s) /\ Forall (environments D) (probes s).
Definition typable {n} (D:Ctx nat n) (t:Term nat n):=exists T,typed D t T.
Inductive legal {n} (D:Ctx nat n):state n->state n->Prop:=
| administrative s t:admin s t->legal D s t
| beta {k} (G:Ctx nat k) A b e x s q:
 legal D (State (pack G (lam A b) e) (x::s) q) (State (pack (G&A) b (fin_match x e)) s q)
| eliminate {k} (G:Ctx nat k) A B e x q: typed D (read x) (replace (fun i=>read (e i)) A)->
 legal D (State (pack G (Π A B) e) nil (x::q)) (State (pack (G&A) B (fin_match x e)) nil q).
Lemma genuine n D (s t:state n):legal D s t->step s t.
Proof. destruct 1;[left;assumption|right;constructor|right;constructor]. Qed.
Lemma extended n k (D:Ctx nat n) (G:Ctx nat k) e x A :
 TypedSub G D (fun i=>read (e i))->typed D (read x) (replace (fun i=>read (e i)) A)->
 TypedSub (G&A) D (fun i=>read (fin_match x e i)).
Proof. intros S X i;rewrite read_cons. rewrite (replace_ext _ _ (read_cons n k e x)).
 exact (typed_sub_cons _ _ _ _ _ S X i). Qed.
Lemma domain_of_application n (D:Ctx nat n) A b x l T :
 typed D (apps (app (lam A b) x) l) T->typed D x A.
Proof. intros H;assert (H0:exists U,typed D (app (lam A b) x) U) by (eapply apps_typed_prefix;exact H).
 destruct H0 as [U U0];destruct (app_inversion RankSorts _ _ _ U0) as [A' [B [F [X _]]]].
 destruct (λ_inversion RankSorts _ _ _ F) as [r [C [PA [_ Eq]]]];apply equiv_Π_inversion in Eq as [E _].
 eapply typ_conv;eassumption.
Qed.
Theorem maintain n (D:Ctx nat n) (s t:state n) (DW:@wf nat RankSorts n D):
 legal D s t->all_env D s->typable D (display s)->all_env D t /\ typable D (display t).
Proof.
 intros K E [T H];destruct K.
 - destruct H0;split;[unfold all_env in *;cbn [focus pending probes environments] in *;intuition|exists T;exact H|
 unfold all_env in *;cbn [focus pending probes environments] in *;destruct E as [[S V] [P Q]];split;[split;assumption|split;[constructor;[split;assumption|assumption]|assumption]]|exists T;exact H].
 - destruct E as [[S V] [P Q]];inversion P;subst.
   assert (X:typed D (read x) (replace (fun i=>read (e i)) A)) by (eapply domain_of_application;exact H).
   split.
   + unfold all_env;cbn [focus pending probes environments];repeat split;try assumption.
     * eapply extended;eassumption.
     * intro i;dependent elimination i;cbn [fin_match];auto.
   + exists T;eapply subject_reduction;[exact H|exact DW|]. unfold display;cbn [focus pending read map apps replace].
     apply under_spine;rewrite <-instantiate;apply step_beta.
 - destruct E as [[S V] [P Q]];inversion Q;subst;split.
   + unfold all_env;cbn [focus pending probes environments];repeat split;try assumption.
     * eapply extended;eassumption.
     * intro i;dependent elimination i;cbn [fin_match];auto.
   + unfold display in *;cbn [focus pending map read apps replace] in *.
     destruct (Π_inversion RankSorts _ _ _ H) as [a [b [r [_ [_ [PB _]]]]]].
     exists (𝓤 b);rewrite <-instantiate;change (typed D (subst (replace (transpose (fun i=>read (e i))) B) (read x)) (subst (𝓤 b) (read x))).
     eapply substitution_lemma;eassumption.
Qed.
Theorem typed_trace n D (s t:state n) (DW:@wf nat RankSorts n D) (H:RTC (legal D) s t):
 all_env D s->typable D (display s)->all_env D t /\ typable D (display t).
Proof. induction H;[auto|];intros;destruct (maintain _ _ _ _ DW H H1 H2);auto. Qed.
End ClassifierProbeTyping.
Print Assumptions ClassifierProbeTyping.maintain.
Print Assumptions ClassifierProbeTyping.typed_trace.
