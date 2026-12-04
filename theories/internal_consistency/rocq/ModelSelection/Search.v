(** Extremal witnesses for one fixed object-R formula. Its newest variable
    is the candidate index. All other free variables are parameters. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Robinson Require Import FiniteFold.
From Uniform Require Language.
From UniformLogic Require Branch.
From ModelSelection Require SearchBounded.
Import ListNotations FirstOrder FunctionalSyntax.
Local Abbreviation v0 := (variable fzero).
Local Abbreviation shift := (trename fsucc).
Local Abbreviation all_at_most := SearchBounded.all_bounded.

Inductive side := greatest | least.
Definition order {n} (s : side) (y x : term n) :=
 match s with greatest => less_equal y x | least => less_equal x y end.
Definition precedes (s : side) (j i : nat) :=
 match s with greatest => i < j | least => j < i end.

Definition guard {n} s (P : formula (S n)) (b x : term n) :=
 conjunction (less_equal x b) (conjunction (instantiate P x)
  (all_at_most (implication P (order s v0 (shift x))) b)).
Definition absent {n} (P : formula (S n)) (b : term n) :=
 all_at_most (neg P) b.
Definition body {n} s (P : formula (S n)) (b : term n) :=
 conjunction (less_equal v0 (shift b)) (conjunction P
  (all_at_most (implication (frename (weak fsucc) P) (order s v0 (shift v0))) (shift b))).
Definition found {n} s (P : formula (S n)) (b : term n) := existential (body s P b).

Lemma body_at {n} s (P : formula (S n)) b x : instantiate (body s P b) x = guard s P b x.
Proof.
 assert (keep : fsubst (lift_sub (fin_match x variable)) (frename (weak fsucc) P) = P).
 { apply Branch.cancel_formula;intro i;dependent elimination i;reflexivity. }
 destruct s;unfold body, guard, SearchBounded.all_bounded, instantiate, order;
 cbn [fsubst tsubst fin_match lift_sub];rewrite Language.lift_tm,!instance_shift_term,keep;reflexivity.
Qed.
Lemma put {n} G s (P : formula (S n)) b x :
 derives G (guard s P b x) -> derives G (found s P b).
Proof. intro hit;apply (existential_intro _ _ _ x);now rewrite body_at. Qed.
Lemma at_candidate {n} G s (P : formula (S n)) b x y :
 derives G (guard s P b x) -> derives G (less_equal y b) -> derives G (instantiate P y) ->
 derives G (order s y x).
Proof.
 intros hit fit py.
 pose proof (conjunction_right _ _ _ _ (conjunction_right _ _ _ _ hit)) as all.
 pose proof (SearchBounded.read _ _ _ y all fit) as check.
 destruct s;unfold instantiate,order in check;cbn [fsubst tsubst fin_match] in check;
 rewrite instance_shift_term in check;exact (implication_elim _ _ _ _ check py).
Qed.
Lemma absent_at {n} G (P : formula (S n)) b t :
 derives G (absent P b) -> derives G (less_equal t b) -> derives G (neg (instantiate P t)).
Proof. apply (SearchBounded.read G (neg P)). Qed.

(** To verify a literal winner only strictly preferred indices need refutations. *)
Theorem ground {n} G s (P : formula (S n)) m i
 (fit : i <= m) (hit : derives G (instantiate P (numeral i)))
 (skipped : forall j, j <= m -> precedes s j i -> derives G (neg (instantiate P (numeral j)))) :
 derives G (guard s P (numeral m) (numeral i)).
Proof.
 apply conjunction_intro; [now apply numeral_order|].
 apply conjunction_intro; [exact hit|].
 apply SearchBounded.standard;intros j hj.
 destruct s;unfold instantiate,order;cbn [fsubst tsubst fin_match];rewrite instance_shift_term;
 apply implication_intro.
 - destruct (Nat.le_gt_cases j i) as [le|past];[now apply numeral_order|].
   apply source_ex_falso;eapply implication_elim;[apply under;exact (skipped j hj past)|apply here_rule].
 - destruct (Nat.le_gt_cases i j) as [le|past];[now apply numeral_order|].
   apply source_ex_falso;eapply implication_elim;[apply under;exact (skipped j hj past)|apply here_rule].
Qed.
Theorem ground_absent {n} G (P : formula (S n)) m :
 (forall j, j <= m -> derives G (neg (instantiate P (numeral j)))) ->
 derives G (absent P (numeral m)).
Proof. apply (SearchBounded.standard G (neg P) m). Qed.

(** The scan visits m,...,0 for a maximum and 0,...,m for a minimum. Its
    positive/negative split is a deduction in R, even for an undecided P. *)
Local Definition position s m i := match s with greatest => m-i | least => i end.
Local Lemma scan {n} (P : formula (S n)) s m fuel : forall cursor G,
 cursor + fuel = S m ->
 (forall j, j <= m -> position s m j < cursor -> derives G (neg (instantiate P (numeral j)))) ->
 derives G (disjunction (absent P (numeral m)) (found s P (numeral m))).
Proof.
 induction fuel as [|fuel ih];intros cursor G count prior.
 - apply disjunction_left,ground_absent;intros j hj;apply prior;[exact hj|destruct s;cbn;lia].
 - set (i := position s m cursor).
   assert (fit : i <= m) by (unfold i;destruct s;cbn;lia).
   apply (Branch.cases G (instantiate P (numeral i))).
   + apply disjunction_right;apply (put _ _ _ _ (numeral i)),ground;
     [exact fit|apply here_rule|].
     intros j hj pref;apply under,prior;[exact hj|].
     unfold i in pref;destruct s;cbn in *;lia.
   + apply (ih (S cursor));[lia|].
     intros j hj seen. destruct (Nat.eq_dec j i) as [->|other];[apply here_rule|].
     apply under,prior;[exact hj|]. unfold i in other;destruct s;cbn in *;lia.
Qed.
Theorem standard {n} G s (P : formula (S n)) m :
 derives G (disjunction (absent P (numeral m)) (found s P (numeral m))).
Proof. apply (scan P s m (S m) 0);[reflexivity|intros;lia]. Qed.
Theorem from_candidate {n} G s (P : formula (S n)) m t :
 derives G (less_equal t (numeral m)) -> derives G (instantiate P t) ->
 derives G (found s P (numeral m)).
Proof.
 intros fit hit;eapply disjunction_elim;[apply (standard G s P m)| |apply here_rule].
 apply source_ex_falso;eapply implication_elim;
 [apply (absent_at _ P (numeral m) t);[apply here_rule|apply under;exact fit]|apply under;exact hit].
Qed.
Corollary from_zero {n} G s (P : formula (S n)) m :
 derives G (instantiate P zero) -> derives G (found s P (numeral m)).
Proof. apply (from_candidate _ _ _ _ (numeral 0));apply numeral_order;lia. Qed.

Local Definition antisymmetry {n} (x y : term n) :=
 implication (less_equal x y) (implication (less_equal y x) (equal x y)).
Local Lemma open_left {n} (x y : term n) :
 instantiate (antisymmetry v0 (shift y)) x = antisymmetry x y.
Proof. unfold instantiate,antisymmetry;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term. Qed.
Local Lemma open_right {n} (x y : term n) :
 instantiate (antisymmetry (shift x) v0) y = antisymmetry x y.
Proof. unfold instantiate,antisymmetry;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term. Qed.
Local Lemma bounded_antisymmetry {n} G m (x y : term n) :
 derives G (less_equal x (numeral m)) -> derives G (less_equal y (numeral m)) ->
 derives G (antisymmetry x y).
Proof.
 intros bx by_. rewrite <- open_left;apply (bound_instance _ m);[exact bx|].
 intros i hi;rewrite open_left,<-open_right;apply (bound_instance _ m);[exact by_|].
 intros j hj;rewrite open_right;apply implication_intro,implication_intro.
 destruct (Nat.lt_trichotomy i j) as [lt|[->|gt]];[|apply equality_refl|].
 - apply source_ex_falso;eapply implication_elim;[exact (above_bound _ j i lt)|apply here_rule].
 - apply source_ex_falso;eapply implication_elim;[exact (above_bound _ i j gt)|apply under,here_rule].
Qed.
Theorem unique {n} G s (P : formula (S n)) m x y :
 derives G (guard s P (numeral m) x) -> derives G (guard s P (numeral m) y) ->
 derives G (equal x y).
Proof.
 intros gx gy. pose (bx := conjunction_left _ _ _ _ gx).
 pose (by_ := conjunction_left _ _ _ _ gy).
 pose (px := conjunction_left _ _ _ _ (conjunction_right _ _ _ _ gx)).
 pose (py := conjunction_left _ _ _ _ (conjunction_right _ _ _ _ gy)).
 pose (yx := at_candidate _ _ _ _ _ _ gx by_ py).
 pose (xy := at_candidate _ _ _ _ _ _ gy bx px).
 pose (anti := bounded_antisymmetry _ _ _ _ bx by_).
 destruct s; eapply implication_elim;[eapply implication_elim;[exact anti|exact xy]|exact yx|
                                      eapply implication_elim;[exact anti|exact yx]|exact xy].
Qed.

Definition bounded_some {n} (P : formula (S n)) (b : term n) :=
 existential (conjunction (less_equal v0 (shift b)) P).
Lemma exclude {n} G (P : formula (S n)) b :
 derives G (absent P b) -> derives G (bounded_some P b) -> derives G falsity.
Proof.
 intros none some. eapply implication_elim;[|exact none]. apply implication_intro.
 eapply existential_elim;[apply under;exact some|].
 set (A := implication (less_equal v0 (shift b)) (neg P)).
 set (cell := conjunction (less_equal v0 (shift b)) P).
 pose (all := under _ _ cell (here_rule (map (frename fsucc) G) (universal (frename (weak fsucc) A)))).
 pose proof (universal_elim _ _ _ v0 all) as rule;rewrite Branch.open_fresh in rule.
 eapply implication_elim; [eapply implication_elim;[exact rule|eapply conjunction_left;apply here_rule]
 |eapply conjunction_right;apply here_rule].
Qed.
Theorem from_some {n} G s (P : formula (S n)) m :
 derives G (bounded_some P (numeral m)) -> derives G (found s P (numeral m)).
Proof.
 intro some;eapply disjunction_elim;[apply (standard G s P m)| |apply here_rule].
 apply source_ex_falso;apply (exclude _ P (numeral m));[apply here_rule|apply under;exact some].
Qed.

(** D uses slot 0 for the diagram code and slot 1 for the index.
    The two searches use the same object bound. *)
Definition has_code {n} (D : formula (S (S n))) (b : term n) :=
 bounded_some D (shift b).
Definition diagram {n} (D : formula (S (S n))) (b : term n) :=
 existential (conjunction (body greatest (has_code D b) b) (found least D (shift b))).
Local Lemma choose_code {n} G (D : formula (S (S n))) m :
 derives G (found greatest (has_code D (numeral m)) (numeral m)) ->
 derives G (diagram D (numeral m)).
Proof.
 intro best;eapply existential_elim;[exact best|].
 set (b := @numeral n m).
 set (cell := conjunction (body greatest (has_code D b) b) (found least D (shift b))).
 apply (existential_intro _ _ (frename (weak fsucc) cell) v0);rewrite Branch.open_fresh.
 unfold cell,b.
 apply conjunction_intro;[apply here_rule|].
 unfold has_code in *;rewrite rename_numeral in *.
 apply from_some;eapply conjunction_left;eapply conjunction_right;apply here_rule.
Qed.
Theorem diagram_standard {n} G (D : formula (S (S n))) m :
 derives G (disjunction (absent (has_code D (numeral m)) (numeral m)) (diagram D (numeral m))).
Proof.
 eapply disjunction_elim;[apply (standard G greatest (has_code D (numeral m)) m)|
 apply disjunction_left,here_rule|apply disjunction_right,choose_code,here_rule].
Qed.
Theorem diagram_from_candidate {n} G (D : formula (S (S n))) m t :
 derives G (less_equal t (numeral m)) ->
 derives G (instantiate (has_code D (numeral m)) t) -> derives G (diagram D (numeral m)).
Proof. intros fit hit;apply choose_code;exact (from_candidate _ greatest _ _ _ fit hit). Qed.

(** Insert the actual pair at its two coordinates. Substituting at the index
    leaves the code variable bound and substitutes through all parameters. *)
Definition at_index {n} (D : formula (S (S n))) (i : term n) :=
 fsubst (lift_sub (fin_match i variable)) D.
Lemma has_code_at {n} (D : formula (S (S n))) b i :
 instantiate (has_code D b) i = bounded_some (at_index D i) b.
Proof.
 unfold instantiate,has_code,bounded_some,at_index;cbn [fsubst tsubst fin_match lift_sub].
 now rewrite Language.lift_tm,instance_shift_term.
Qed.
Theorem diagram_from_pair {n} G (D : formula (S (S n))) m i c :
 derives G (less_equal i (numeral m)) -> derives G (less_equal c (numeral m)) ->
 derives G (instantiate (at_index D i) c) -> derives G (diagram D (numeral m)).
Proof.
 intros bi bc actual;apply (diagram_from_candidate _ _ _ i);[exact bi|].
 rewrite has_code_at;apply (existential_intro _ _ _ c);apply conjunction_intro;[|exact actual].
 unfold instantiate;cbn [fsubst tsubst fin_match];now rewrite instance_shift_term.
Qed.

Print Assumptions standard.
Print Assumptions from_zero.
Print Assumptions ground.
Print Assumptions ground_absent.
Print Assumptions unique.
Print Assumptions diagram_standard.
Print Assumptions diagram_from_candidate.
Print Assumptions diagram_from_pair.
