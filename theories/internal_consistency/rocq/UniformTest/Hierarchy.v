(** The ordinal-fragment test interprets the hierarchy operator by its
    first code. This concrete base-H theorem detects that choice. *)
From Stdlib Require Import List.
From PTSrk Require Import -(notations) Syntax.
From Robinson Require FiniteFold.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Hilbert Theories.
From UniformLogic Require Branch.
From Uniform Require Selector.
From UniformTest Require Order Ordinal Diagram Selected.
Import ListNotations FirstOrder FunctionalSyntax.
Module H := Hw.Syntax.
Local Definition a := H.Var 0.
Local Definition b := Theories.vh a.
Definition law := Theories.hierarchy_formula a b.
Definition claim := H.All law.
Definition lines := Hilbert.gen_certificate (Hilbert.ax_certificate (Theories.HV a b) law) law.
Lemma accepted : Theories.check_proof Theories.TH lines claim = true.
Proof. exact eq_refl. Qed.

Local Lemma all_at {n} s G (env : nat -> term n) p x :
 derives G (Branch.translate (Ordinal.interpretation s) env (H.All p)) ->
 derives G (Order.domain s x) ->
 derives G (Branch.translate (Ordinal.interpretation s) (Ordinal.push x env) p).
Proof.
 intros all dx; pose proof (universal_elim _ _ _ x all) as at_x.
 unfold instantiate in at_x; cbn [Branch.translate fsubst] in at_x.
 change (derives G (implication (fsubst (fin_match x variable) (Order.domain s (variable fzero)))
    (fsubst (fin_match x variable) (Branch.translate (Ordinal.interpretation s) (Branch.bind env) p)))) in at_x.
 rewrite Ordinal.domain_sub in at_x.
 assert (E : forall i, tsubst (fin_match x variable) (Branch.bind env i) = Ordinal.push x env i)
   by (intros [|i]; [reflexivity|apply FiniteFold.instance_shift_term]).
 rewrite (Ordinal.translation_sub _ _ _ _ _ _ _ E) in at_x. exact (implication_elim _ _ _ _ at_x dx).
Qed.

Local Definition body := H.And (Theories.mem (H.Var 0) (H.Var 1))
   (Theories.subset (Theories.vh (H.Var 1)) (Theories.vh (H.Var 0))).

Local Lemma bad_instance {n} s G (env : nat -> term n)
 (one : env 0 = numeral (S (Order.start s))) :
 derives G (neg (Branch.translate (Ordinal.interpretation s) env law)).
Proof.
 set (m := Order.start s).
 set (L := Order.member (@numeral n m) (numeral m)).
 set (R := Branch.translate (Ordinal.interpretation s) env (H.Ex body)).
 change (derives G (neg (neg (implication (implication L R) (neg (implication R L)))))).
 assert (empty : derives G (neg L)).
 { apply implication_intro. pose proof (Branch.here G L) as invalid.
   eapply implication_elim; [exact (conjunction_right _ _ _ _ invalid)|apply equality_refl]. }
 assert (positive : derives G R).
 { apply (Ordinal.ex_at s G env _ (numeral m)); [exact (Order.domain_name G s 0)|].
   apply Ordinal.both.
   - change (derives G (Order.member (numeral m) (env 0))). rewrite one.
     eapply Order.named_member; [apply equality_refl|apply PeanoNat.Nat.lt_succ_diag_r].
   - apply universal_intro,implication_intro,implication_intro,Branch.here. }
 apply implication_intro. eapply implication_elim; [apply Branch.here|].
 apply implication_intro,implication_intro. eapply implication_elim.
 - apply Branch.under,Branch.under,Branch.under; exact empty.
 - eapply implication_elim; [apply Branch.here|apply Branch.under,Branch.under,Branch.under; exact positive].
Qed.

Lemma refutes s : @derives 0 [] (neg (Branch.translate (Ordinal.interpretation s) Diagram.origin claim)).
Proof.
 apply implication_intro.
 set (code := @numeral 0 (S (Order.start s))).
 eapply implication_elim; [apply (bad_instance s _ (Ordinal.push code Diagram.origin) eq_refl)|].
 apply all_at; [apply Branch.here|exact (Order.domain_name _ s 1)].
Qed.

Theorem mixed_refutes : derives [] (neg (Selected.classifier claim)).
Proof.
 apply implication_intro, (Branch.cases _ Selector.finite_branch).
 - eapply implication_elim; [apply Branch.under,Branch.under; exact (refutes false)|].
   apply (proj1 (Branch.on_left Selector.finite_branch (Ordinal.interpretation false)
     (Ordinal.interpretation true) claim 0 Diagram.origin)); [now left|apply Branch.under,Branch.here].
 - eapply implication_elim; [apply Branch.under,Branch.under; exact (refutes true)|].
   apply (proj1 (Branch.on_right Selector.finite_branch (Ordinal.interpretation false)
     (Ordinal.interpretation true) claim 0 Diagram.origin)); [now left|apply Branch.under,Branch.here].
Qed.
Print Assumptions accepted.
Print Assumptions mixed_refutes.

From Interpretation_of_R.functional Require DirectRFunctionalCountermodel.
Corollary no_transport :
  ~ (forall p, Theories.Provable Theories.TH p -> derives [] (Selected.classifier p)).
Proof.
 intro transport.
 pose proof (transport _ (@Theories.object_checker_sound _ _ _ accepted)) as positive.
 apply DirectRFunctionalCountermodel.FunctionalCountermodel.order_reflexivity_underivable.
 apply source_ex_falso; exact (implication_elim _ _ _ _ mixed_refutes positive).
Qed.
Print Assumptions no_transport.
