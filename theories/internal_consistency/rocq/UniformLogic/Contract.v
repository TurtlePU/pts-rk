(** Recover the necessary branch deductions and read the derived Hw Ex as
    an actual R existential over admitted elements. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From UniformLogic Require Import Branch.
Import ListNotations FirstOrder FunctionalSyntax.

Theorem exact_branches selector l r p n (env : nat -> term n) G :
 derives G (translate (mix selector l r) env p) <->
 (derives (guard selector n :: G) (translate l env p) /\
  derives (neg (guard selector n) :: G) (translate r env p)).
Proof.
 split.
 - intro d; split; [apply (proj1 (on_left selector l r p n env))|
   apply (proj1 (on_right selector l r p n env))]; auto using in_eq, under.
 - intros [L R]; exact (merge selector l r p n env G L R).
Qed.

Lemma exists_write {n} G (D A : formula (S n))
 (h : derives G (neg (universal (implication D (neg A))))) :
 derives G (existential (conjunction D A)).
Proof.
 apply classical, implication_intro. eapply implication_elim; [exact (under _ _ _ h)|].
 apply universal_intro, implication_intro, implication_intro.
 eapply (implication_elim _ _ (frename fsucc (existential (conjunction D A)))).
 - apply hypothesis; right;right;now left.
 - apply (existential_intro _ _ (frename (weak fsucc) (conjunction D A)) (variable fzero)); rewrite open_fresh.
   apply conjunction_intro; [apply under,here|apply here].
Qed.
Lemma exists_read {n} G (D A : formula (S n))
 (h : derives G (existential (conjunction D A))) :
 derives G (neg (universal (implication D (neg A)))).
Proof.
 apply implication_intro; eapply existential_elim; [exact (under _ _ _ h)|].
 set (body := implication D (neg A)).
 assert (all0 : derives (conjunction D A :: map (frename fsucc) (universal body :: G))
       (universal (frename (weak fsucc) body))) by (apply hypothesis;right;now left).
 pose proof (universal_elim _ _ _ (variable fzero) all0) as inst; rewrite open_fresh in inst.
 eapply implication_elim; [eapply implication_elim; [exact inst|eapply conjunction_left;apply here]|
  eapply conjunction_right;apply here].
Qed.
Theorem existential_meaning I p n (env : nat -> term n) G :
 derives G (translate I env (H.Ex p)) <->
 derives G (existential (conjunction (domain I (variable fzero)) (translate I (bind env) p))).
Proof. split; [apply exists_write|apply exists_read]. Qed.
Lemma inhabitance {n} G (D A : formula (S n)) :
 derives G (existential (conjunction D A)) -> derives G (existential D).
Proof.
 intro h; eapply existential_elim; [exact h|].
 apply (existential_intro _ _ (frename (weak fsucc) D) (variable fzero)); rewrite open_fresh.
 eapply conjunction_left;apply here.
Qed.
Theorem active_domains s l r p n (env : nat -> term n) G
 (exists_in_mix : derives G (translate (mix s l r) env (H.Ex p))) :
 derives (guard s n :: G) (existential (domain l (variable fzero))) /\
 derives (neg (guard s n) :: G) (existential (domain r (variable fzero))).
Proof.
 destruct (proj1 (exact_branches s l r (H.Ex p) n env G) exists_in_mix) as [L R].
 split; eapply inhabitance; [exact (exists_write _ _ _ L)|exact (exists_write _ _ _ R)].
Qed.
Print Assumptions exact_branches.
Print Assumptions existential_meaning.
Print Assumptions active_domains.

(** Internal comparison to putting the switch around the complete formula. *)
Theorem guard_formula s l r p n (env : nat -> term n) G :
 derives G (FunctionalSyntax.iff (translate (mix s l r) env p)
  (choose (guard s n) (translate l env p) (translate r env p))).
Proof.
 set (m := translate (mix s l r) env p).
 apply conjunction_intro; apply implication_intro.
 - destruct (proj1 (exact_branches s l r p n env (m::G)) (here G m)) as [L R].
   apply conjunction_intro;apply implication_intro;assumption.
 - apply (proj2 (exact_branches s l r p n env _)); split.
   + apply (proj1 (selected_left (guard s n) (translate l env p) (translate r env p))); [now left|apply under,here].
   + apply (proj1 (selected_right (guard s n) (translate l env p) (translate r env p))); [now left|apply under,here].
Qed.
Print Assumptions guard_formula.
