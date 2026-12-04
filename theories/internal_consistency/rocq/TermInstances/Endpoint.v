(** The original HExt and HV tags at arbitrary open terms. Both eliminations
    and both modus ponens steps keep the same selected physical bank. *)
From PTSrk Require Import -(notations) Syntax.
From Interpretation_of_R.functional Require Import DirectRFirstOrder DirectRFunctionalSyntax.
From Hw Require Syntax Theories.
From Uniform Require Import Language.
From ModelQuery Require Import World.
From HSepAdapter Require Graph.
From SelectedModel Require Certificate.
From ModelPacking Require Registers.
From ModelChoice Require Selected.
From ModelData Require Extensional.
From Algebraic Require Admission Domain Lines.
From LineInstantiate Require Endpoint.
From TermInstances Require Tags Universal.
Import FirstOrder FunctionalSyntax.
Module H:=Hw.Syntax. Module T:=Hw.Theories. Module C:=SelectedModel.Certificate.

Theorem from_table w k (t:nat->term(dim w)) a b
 (physical:Lines.frame w t)(checked:proves w(fm t TableHierarchy.Check.validator))
 (anti:if k:bool then True else proves w(fm t Extensional.validator))
 (A:T.term_wf T.TH a=true)(B:T.term_wf T.TH b=true) :
 Lines.valid w(Tags.law k a b).
Proof.
 destruct physical as [top [period [mem image]]].
 pose (laws:=Graph.from_checked (w:=w) t top period image checked).
 destruct(Tags.checks k a b A B)as[first second].
 refine(Lines.mp w (H.All(Tags.inner k b)) _ (LineInstantiate.Endpoint.instantiate w _ _ _ laws second) _).
 exact(Lines.mp w (Tags.closed k) _ (LineInstantiate.Endpoint.instantiate w _ _ _ laws first)
       (Universal.from_table w k t (conj top(conj period(conj mem image))) checked anti)).
Qed.

Theorem at_report {n} G (score:term n) xs (chosen:Admission.report G score xs) k a b
 (A:T.term_wf T.TH a=true)(B:T.term_wf T.TH b=true):
 Lines.valid (Domain.world G xs)(Tags.law k a b).
Proof.
 pose proof(conjunction_left _ _ _ _ (proj1(Admission.certificates G score xs chosen))) as recorded.
 change(derives G(fm(Selected.registers xs)(Registers.later C.geometry)))in recorded.
 rewrite(Registers.formula_at C.geometry n _ (C.table xs) (fun _=>eq_refl))in recorded.
 apply(from_table (Domain.world G xs) k (C.table xs) a b);[repeat split;reflexivity|
   exact(conjunction_left _ _ _ _ recorded)|destruct k;[exact I|exact(conjunction_right _ _ _ _ recorded)]|exact A|exact B].
Qed.
Definition hierarchy {n} G (b:term n) xs selected := at_report G b xs selected true.
Definition extensionality {n} G (b:term n) xs selected := at_report G b xs selected false.

Theorem accepted {n} G (score:term n) xs (chosen:Admission.report G score xs) k a b p
 (ok:T.axiom_formula T.THFinite(Tags.tag k a b)=Some p) : Lines.valid (Domain.world G xs)p.
Proof. destruct(Tags.actual k a b p ok)as[A[B ->]];apply(at_report _ _ _ chosen _ _ _ A B). Qed.
Print Assumptions hierarchy.
Print Assumptions extensionality.
Print Assumptions accepted.
