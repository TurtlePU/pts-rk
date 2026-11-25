(** Count construction of the emitted parallel trace and final occurrence
    address. The accumulator avoids repeatedly appending the address prefix. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass
  CertificateProfileEquality CertificateParallelTraces PositiveNormalizationReductionProfile
  ScopedTermZipper ScopedQueryMoves ScopedQueryExecution.

Module ScopedQueryCosts.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateProfileEquality.CertificateProfileEquality CertificateParallelTraces.CertificateParallelTraces
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution.

Fixpoint parallel_run {n} (p : StepCode n) : instruction n*nat :=
  match p with
  | Contract A b u=>(Beta A (Stay b) (Stay u),1)
  | PiLeft p B=>let r:=parallel_run p in (Product (fst r) (Stay B),1+snd r)
  | PiRight A p=>let r:=parallel_run p in (Product (Stay A) (fst r),1+snd r)
  | LamLeft p b=>let r:=parallel_run p in (Lambda (fst r) (Stay b),1+snd r)
  | LamRight A p=>let r:=parallel_run p in (Lambda (Stay A) (fst r),1+snd r)
  | AppLeft p u=>let r:=parallel_run p in (Application (fst r) (Stay u),1+snd r)
  | AppRight f p=>let r:=parallel_run p in (Application (Stay f) (fst r),1+snd r)
  end.
Theorem parallel_value n (p : StepCode n) : fst (parallel_run p)=parallel_of_step p.
Proof. induction p;cbn [parallel_run parallel_of_step fst];congruence. Qed.
Theorem parallel_work n (p : StepCode n) : snd (parallel_run p)<=step_mass p.
Proof. induction p;cbn [parallel_run step_mass snd];lia. Qed.

Fixpoint trace_run {n} (ps : list (StepCode n)) : list (instruction n)*nat :=
  match ps with
  | Datatypes.nil=>(Datatypes.nil,1)
  | Datatypes.cons p ps=>let r:=parallel_run p in let s:=trace_run ps in
    (Datatypes.cons (fst r) (fst s),1+snd r+snd s)
  end.
Theorem trace_value n (ps : list (StepCode n)) : fst (trace_run ps)=map parallel_of_step ps.
Proof. induction ps;cbn [trace_run fst map];rewrite ?parallel_value,?IHps;reflexivity. Qed.
Theorem trace_work n (ps : list (StepCode n)) : forall t u H M,
  Profile t H M -> connected ps t u -> snd (trace_run ps)<=1+length ps*(M+1).
Proof.
  induction ps as [|p ps IH];intros t u H M HP HC;cbn [trace_run snd length];[lia|].
  cbn [connected] in HC;destruct HC as [ES HC].
  pose proof (parallel_work _ p) as HW;pose proof (step_mass_source _ p) as HM.
  rewrite ES in HM;pose proof (profile_nodes _ _ _ _ HP).
  assert (PQ : Profile (step_target p) H M).
  { eapply profile_after;[exact HP|rewrite <-ES;apply CertificateAdequacy.step_code_sound]. }
  pose proof (IH _ _ _ _ PQ HC);nia.
Qed.

Fixpoint address_run {n k} (z : zipper n k) (tail : list bool) : list bool*nat :=
  match z with
  | Top=>(tail,1)
  | ZPiLeft z _ | ZLamLeft z _ | ZAppLeft z _=>
    let r:=address_run z (Datatypes.cons false tail) in (fst r,1+snd r)
  | ZPiRight z _ | ZLamRight z _ | ZAppRight z _=>
    let r:=address_run z (Datatypes.cons true tail) in (fst r,1+snd r)
  end.
Theorem address_value n k (z : zipper n k) : forall tail,
  fst (address_run z tail)=List.app (address z) tail.
Proof.
  induction z;intro tail;cbn [address_run address fst];rewrite ?IHz;try reflexivity;
    rewrite <-app_assoc;reflexivity.
Qed.
Theorem address_work n k (z : zipper n k) : forall tail,
  snd (address_run z tail)=length (address z)+1.
Proof.
  induction z;intro tail;cbn [address_run address snd];rewrite ?IHz,?app_length;cbn [length];lia.
Qed.
Definition position_run {k} (x : configuration k) :=
  match x with Focus z _=>address_run z Datatypes.nil end.
Theorem position_value k (x : configuration k) : fst (position_run x)=position x.
Proof. destruct x as [n z t];cbn [position_run position];rewrite address_value,app_nil_r;reflexivity. Qed.
Theorem position_work k (x : configuration k) : snd (position_run x)=length (position x)+1.
Proof. destruct x as [n z t];apply address_work. Qed.

Definition traversal_charge H M :=
  (H+M+1)*(expansion_charge M+2)+(1+H*(M+1))+(M+1).
Theorem traversal_work actions k (x y : configuration k) ps H M :
  Profile (root x) H M -> fst (execute actions x)=Some (y,ps) ->
  snd (execute actions x)+snd (trace_run ps)+snd (position_run y)<=traversal_charge H M.
Proof.
  intros HP EX;destruct (execute_connected _ _ _ _ _ EX) as [HC HL].
  pose proof (executed_action_bound _ _ _ _ _ _ _ HP EX) as HA.
  pose proof (execute_work actions _ _ _ _ HP) as HW.
  pose proof (trace_work _ _ _ _ _ _ HP HC) as HT.
  destruct (HP _ _ (connected_steps _ _ _ _ HC)) as [HS HN].
  rewrite position_work;pose proof (position_nodes _ y);unfold traversal_charge;nia.
Qed.

End ScopedQueryCosts.
Print Assumptions ScopedQueryCosts.parallel_value.
Print Assumptions ScopedQueryCosts.parallel_work.
Print Assumptions ScopedQueryCosts.trace_value.
Print Assumptions ScopedQueryCosts.trace_work.
Print Assumptions ScopedQueryCosts.address_value.
Print Assumptions ScopedQueryCosts.address_work.
Print Assumptions ScopedQueryCosts.traversal_work.
