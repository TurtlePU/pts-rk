(** Every element of the originally selected carrier has a unique second
    coordinate, even when a nonstandard search misses a rank or is ambiguous. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require FiniteFold.
From UniformLogic Require Branch.
From UniformEmpty Require Carrier.
From HierarchyTest Require Graphs Language.
Import ListNotations FirstOrder FunctionalSyntax.
Local Notation "'sh' x" := (trename fsucc x) (at level 10).
Local Abbreviation v0 := (variable fzero).
Local Abbreviation mp d h := (implication_elim _ _ _ _ d h).
Local Abbreviation leftp d := (conjunction_left _ _ _ _ d).
Local Abbreviation rightp d := (conjunction_right _ _ _ _ d).
Definition has {n} (c:Carrier.carrier n) (x:term n) :=
 existential (Graphs.admitted (Carrier.lift c) (sh x) v0).
Lemma unlift {n} (c:Carrier.carrier n) t :
 Language.carrier_sub (fin_match t variable) (Carrier.lift c) = c.
Proof. destruct c;cbn;[rewrite FiniteFold.instance_shift_term|];reflexivity. Qed.
Lemma put_band {n} G c (x h:term n) : derives G (Graphs.selected_band c x h) -> derives G (Graphs.any_band c x).
Proof. intro v;apply (existential_intro _ _ _ h). unfold instantiate.
 rewrite Language.selected_sub,unlift,FiniteFold.instance_shift_term;exact v. Qed.
Lemma compare {n} G c (x h k:term n) :
 derives G (Graphs.only_band c x h) -> derives G (Graphs.self_band c x k) -> derives G (equal k h).
Proof. intros one cell;pose proof (universal_elim _ _ _ k one) as q. unfold instantiate in q.
 cbn [fsubst tsubst] in q;rewrite Language.slot_sub,unlift,!FiniteFold.instance_shift_term in q.
 exact (mp q cell). Qed.
Lemma selected_full {n} G c (x h:term n) : derives G (Graphs.selected_band c x h) ->
 derives G (Graphs.selected_band c h h).
Proof. intro d. apply conjunction_intro.
 - apply conjunction_intro;[exact (leftp (leftp d))|]. apply conjunction_intro;exact (rightp (rightp (leftp d))).
 - apply conjunction_intro;exact (rightp (rightp d)).
Qed.
Lemma project {n} G c (x h:term n) : derives G (Carrier.domain c x) ->
 derives G (Graphs.selected_band c x h) -> derives G (Graphs.admitted c x h).
Proof.
 intros dx d;apply conjunction_intro;apply conjunction_intro.
 - exact dx.
 - apply disjunction_left;exact d.
 - exact (leftp (leftp d)).
 - apply disjunction_left;exact (selected_full G c x h d).
Qed.
Lemma put {n} G c (x h:term n) : derives G (Graphs.admitted c x h) -> derives G (has c x).
Proof. intro d; apply (existential_intro _ _ _ h). unfold instantiate.
 rewrite Language.admit_sub,unlift,FiniteFold.instance_shift_term;exact d. Qed.
Local Lemma carrier_ren {n} c (x:term n) : frename fsucc (Carrier.domain c x) =
 Carrier.domain (Carrier.lift c) (sh x).
Proof. destruct c;[reflexivity|apply UniformTarget.Cut.rename_good]. Qed.
Theorem total {n} G c (x:term n) : derives G (implication (Carrier.domain c x) (has c x)).
Proof.
 apply (Branch.cases G (Graphs.any_band c x)).
 - eapply existential_elim;[apply Branch.here|]. apply implication_intro.
   apply (existential_intro _ _ _ v0);rewrite Branch.open_fresh.
   apply project;[rewrite <-carrier_ren;apply Branch.here|apply Branch.under,Branch.here].
 - apply implication_intro. apply (put _ c x x). apply conjunction_intro;apply conjunction_intro;
   [apply Branch.here| |apply Branch.here|];apply disjunction_right,conjunction_intro;
   [apply equality_refl|apply Branch.under,Branch.here|apply equality_refl|apply Branch.under,Branch.here].
Qed.
Local Lemma band_or_default {n} G c (x h k:term n)
 (b:derives G (Graphs.selected_band c x h)) (r:derives G (Graphs.row c x k)):
 derives G (equal k h).
Proof.
 eapply disjunction_elim;[exact (rightp r)| |].
 - eapply compare;[exact (Branch.under _ _ _ (leftp (rightp b)))|eapply conjunction_left;apply Branch.here].
 - apply source_ex_falso. eapply implication_elim;[eapply conjunction_right;apply Branch.here|
   apply (put_band _ c x h),Branch.under;exact b].
Qed.
Local Lemma through {n} G (x h k:term n) (left:derives G(equal x h)) (right:derives G(equal x k)) :
 derives G(equal h k).
Proof.
 pose (P:=equal (trename fsucc h) (variable (@fzero n))).
 assert (inst:forall y,instantiate P y = equal h y).
 { intro y;unfold instantiate,P;cbn [fsubst tsubst fin_match];now rewrite FiniteFold.instance_shift_term. }
 rewrite <-inst. eapply equality_replace;[exact right|rewrite inst;apply FiniteFold.eq_sym_rule,left].
Qed.
Theorem unique {n} G c (x h k:term n)
 (a:derives G (Graphs.admitted c x h)) (b:derives G (Graphs.admitted c x k)):
 derives G (equal h k).
Proof.
 eapply disjunction_elim;[exact (rightp (leftp a))| |].
 - apply FiniteFold.eq_sym_rule. eapply band_or_default;[apply Branch.here|apply Branch.under;exact (leftp b)].
 - eapply disjunction_elim;[apply Branch.under;exact (rightp (leftp b))| |].
   + apply source_ex_falso. eapply implication_elim;[eapply conjunction_right;apply Branch.under,Branch.here|
     apply (put_band _ c x k),Branch.here].
   + eapply (through _ x h k);eapply conjunction_left;
       [apply Branch.under,Branch.here|apply Branch.here].
Qed.
Print Assumptions total.
Print Assumptions unique.
