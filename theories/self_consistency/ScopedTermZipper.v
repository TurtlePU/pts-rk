(** Scoped term occurrences and literal lifting of local reduction data.
    A zipper retains annotations and siblings, computes the actual context,
    and turns a local step into one step of the original whole term. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateParallelTraces CertificateTermFocus.

Module ScopedTermZipper.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateParallelTraces.CertificateParallelTraces CertificateTermFocus.CertificateTermFocus.

Inductive zipper : nat->nat->Type :=
| Top {n} : zipper n n
| ZPiLeft {n k} : zipper n k -> Term nat (S n) -> zipper n k
| ZPiRight {n k} : zipper n k -> Term nat n -> zipper (S n) k
| ZLamLeft {n k} : zipper n k -> Term nat (S n) -> zipper n k
| ZLamRight {n k} : zipper n k -> Term nat n -> zipper (S n) k
| ZAppLeft {n k} : zipper n k -> Term nat n -> zipper n k
| ZAppRight {n k} : zipper n k -> Term nat n -> zipper n k.

Fixpoint plug {n k} (z : zipper n k) : Term nat n->Term nat k :=
  match z in zipper m j return Term nat m->Term nat j with
  | Top=>fun t=>t
  | ZPiLeft z B=>fun t=>plug z (Π t B)
  | ZPiRight z A=>fun t=>plug z (Π A t)
  | ZLamLeft z b=>fun t=>plug z (lam t b)
  | ZLamRight z A=>fun t=>plug z (lam A t)
  | ZAppLeft z u=>fun t=>plug z (app t u)
  | ZAppRight z f=>fun t=>plug z (app f t)
  end.
Fixpoint scope {n k} (z : zipper n k) : Ctx nat k->Ctx nat n :=
  match z in zipper m j return Ctx nat j->Ctx nat m with
  | Top=>fun G=>G
  | ZPiLeft z _|ZLamLeft z _|ZAppLeft z _|ZAppRight z _=>fun G=>scope z G
  | ZPiRight z A|ZLamRight z A=>fun G=>scope z G & A
  end.
Fixpoint address {n k} (z : zipper n k) : list bool :=
  match z with
  | Top=>Datatypes.nil
  | ZPiLeft z _|ZLamLeft z _|ZAppLeft z _=>List.app (address z) (Datatypes.cons false Datatypes.nil)
  | ZPiRight z _|ZLamRight z _|ZAppRight z _=>List.app (address z) (Datatypes.cons true Datatypes.nil)
  end.

Lemma walk_append a b x : walk (List.app a b) x=
  match walk a x with Some y=>walk b y|None=>None end.
Proof.
  revert x;induction a as [|side a IH];intro x;cbn [walk List.app];[reflexivity|].
  destruct (child_node side x);[apply IH|reflexivity].
Qed.
Theorem walk_plug n k (z : zipper n k) : forall G t,
  walk (address z) (Node G (plug z t))=Some (Node (scope z G) t).
Proof.
  induction z;intros G u;cbn [address plug scope];try reflexivity.
  all: rewrite walk_append,IHz;reflexivity.
Qed.
Theorem scoped_mass n k (z : zipper n k) : forall G t,
  context_mass (scope z G)+nodes t<=context_mass G+nodes (plug z t).
Proof.
  induction z;intros G u;cbn [scope plug];try lia.
  - pose proof (IHz G (Π u t));cbn [nodes] in *;lia.
  - pose proof (IHz G (Π t u));cbn [nodes context_mass] in *;lia.
  - pose proof (IHz G (lam u t));cbn [nodes] in *;lia.
  - pose proof (IHz G (lam t u));cbn [nodes context_mass] in *;lia.
  - pose proof (IHz G (app u t));cbn [nodes] in *;lia.
  - pose proof (IHz G (app t u));cbn [nodes] in *;lia.
Qed.

Fixpoint lift_step {n k} (z : zipper n k) : StepCode n->StepCode k :=
  match z in zipper m j return StepCode m->StepCode j with
  | Top=>fun p=>p
  | ZPiLeft z B=>fun p=>lift_step z (PiLeft p B)
  | ZPiRight z A=>fun p=>lift_step z (PiRight A p)
  | ZLamLeft z b=>fun p=>lift_step z (LamLeft p b)
  | ZLamRight z A=>fun p=>lift_step z (LamRight A p)
  | ZAppLeft z u=>fun p=>lift_step z (AppLeft p u)
  | ZAppRight z f=>fun p=>lift_step z (AppRight f p)
  end.
Theorem lift_step_source n k (z : zipper n k) : forall p,
  step_source (lift_step z p)=plug z (step_source p).
Proof. induction z;intro p;cbn [lift_step plug];rewrite ?IHz;reflexivity. Qed.
Theorem lift_step_target n k (z : zipper n k) : forall p,
  step_target (lift_step z p)=plug z (step_target p).
Proof. induction z;intro p;cbn [lift_step plug];rewrite ?IHz;reflexivity. Qed.

Fixpoint parallel_of_step {n} (p : StepCode n) : instruction n :=
  match p with
  | Contract A b u=>Beta A (Stay b) (Stay u)
  | PiLeft p B=>Product (parallel_of_step p) (Stay B)
  | PiRight A p=>Product (Stay A) (parallel_of_step p)
  | LamLeft p b=>Lambda (parallel_of_step p) (Stay b)
  | LamRight A p=>Lambda (Stay A) (parallel_of_step p)
  | AppLeft p u=>Application (parallel_of_step p) (Stay u)
  | AppRight f p=>Application (Stay f) (parallel_of_step p)
  end.
Theorem parallel_endpoints n (p : StepCode n) :
  source (parallel_of_step p)=step_source p /\ target (parallel_of_step p)=step_target p.
Proof. induction p;cbn [parallel_of_step source target step_source step_target];intuition congruence. Qed.

Definition lift_instruction {n k} (z : zipper n k) (p : StepCode n) := parallel_of_step (lift_step z p).
Theorem lift_endpoints n k (z : zipper n k) p :
  source (lift_instruction z p)=plug z (step_source p) /\
  target (lift_instruction z p)=plug z (step_target p).
Proof.
  unfold lift_instruction;destruct (parallel_endpoints _ (lift_step z p)) as [HS HT].
  rewrite lift_step_source in HS;rewrite lift_step_target in HT;split;assumption.
Qed.
Theorem lift_weight n k (z : zipper n k) p :
  weight (lift_instruction z p)<=2*nodes (plug z (step_source p)).
Proof. pose proof (instruction_weight _ (lift_instruction z p));rewrite (proj1 (lift_endpoints _ _ _ _)) in H;exact H. Qed.

End ScopedTermZipper.
Print Assumptions ScopedTermZipper.walk_plug.
Print Assumptions ScopedTermZipper.scoped_mass.
Print Assumptions ScopedTermZipper.lift_endpoints.
Print Assumptions ScopedTermZipper.lift_weight.
