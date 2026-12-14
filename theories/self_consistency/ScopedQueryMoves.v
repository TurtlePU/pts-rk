(** Literal moves of the query traversal. Descent changes only the focused
    occurrence; expansion constructs one original whole-term beta step. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy CertificateMass
  CertificateProfileEquality CertificateEndpointCost
  CertificateTermFocus ScopedTermZipper PositiveNormalizationCertificates WeakHeadStepExecution.

Module ScopedQueryMoves.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass
  CertificateProfileEquality.CertificateProfileEquality CertificateEndpointCost.CertificateEndpointCost
  CertificateTermFocus.CertificateTermFocus
  ScopedTermZipper.ScopedTermZipper PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Inductive configuration k : Type :=
| Focus {n} : zipper n k -> Term nat n -> configuration k.
Arguments Focus {k n} _ _.
Definition root {k} (x : configuration k) := match x with Focus z t=>plug z t end.
Definition current {k} (G : Ctx nat k) (x : configuration k) := match x with Focus z t=>Node (scope z G) t end.
Definition position {k} (x : configuration k) := match x with Focus z _=>address z end.
Definition descend (side : bool) {k} (x : configuration k) : option (configuration k) :=
  match x with Focus z t=>
    match t with
    | Π A B=>Some (if side then Focus (ZPiRight z A) B else Focus (ZPiLeft z B) A)
    | lam A b=>Some (if side then Focus (ZLamRight z A) b else Focus (ZLamLeft z b) A)
    | app f u=>Some (if side then Focus (ZAppRight z f) u else Focus (ZAppLeft z u) f)
    | _=>None end
  end.
Theorem descend_root side k (x y : configuration k) : descend side x=Some y -> root y=root x.
Proof. destruct x as [n z t];destruct t;cbn [descend];intro E;try discriminate;destruct side;injection E as <-;reflexivity. Qed.
Theorem descend_position side k (x y : configuration k) : descend side x=Some y ->
  length (position y)=S (length (position x)).
Proof.
  destruct x as [n z t];destruct t;cbn [descend];intro E;try discriminate;
    destruct side;injection E as <-;cbn [position address];rewrite app_length;cbn [length];lia.
Qed.
Theorem position_current k (G : Ctx nat k) x :
  walk (position x) (Node G (root x))=Some (current G x).
Proof. destruct x as [n z t];apply walk_plug. Qed.

Lemma address_nodes n k (z : zipper n k) : forall t,
  length (address z)+nodes t<=nodes (plug z t).
Proof.
  induction z;intro u;cbn [address plug];rewrite ?app_length;cbn [length];try lia.
  - pose proof (IHz (Π u t));cbn [nodes] in *;lia.
  - pose proof (IHz (Π t u));cbn [nodes] in *;lia.
  - pose proof (IHz (lam u t));cbn [nodes] in *;lia.
  - pose proof (IHz (lam t u));cbn [nodes] in *;lia.
  - pose proof (IHz (app u t));cbn [nodes] in *;lia.
  - pose proof (IHz (app t u));cbn [nodes] in *;lia.
Qed.

Theorem position_nodes k (x : configuration k) : length (position x)<=nodes (root x).
Proof. destruct x as [n z t];pose proof (address_nodes _ _ z t);cbn [position root];lia. Qed.

Definition expand {k} (w : WCert) (x : configuration k) : option (StepCode k*configuration k)*nat :=
  match x with Focus z t=>let r:=WeakHeadStepExecution.run t w in
    match fst r with
    | None=>(None,1+snd r)
    | Some p=>let ep:=step_endpoints_run p in
      (Some (lift_step z p,Focus z (snd (fst ep))),2+snd r+length (address z)+snd ep)
    end
  end.
Theorem expand_endpoints k w (x y : configuration k) p :
  fst (expand w x)=Some (p,y) -> step_source p=root x /\ step_target p=root y.
Proof.
  destruct x as [n z t];cbn [expand];destruct (WeakHeadStepExecution.run t w) as [[q|] c] eqn:E;
    cbn [fst];[|discriminate].
  rewrite step_endpoints_value;cbn [snd];intro F;injection F as <- <-;cbn [root].
  rewrite lift_step_source,lift_step_target.
  rewrite (WeakHeadStepExecution.run_source w _ t q ltac:(rewrite E;reflexivity));split;reflexivity.
Qed.
Theorem expand_position k w (x y : configuration k) p :
  fst (expand w x)=Some (p,y) -> position y=position x.
Proof.
  destruct x as [n z t];cbn [expand];destruct (WeakHeadStepExecution.run t w) as [[q|] c] eqn:E;
    cbn [fst];[|discriminate].
  intro F;injection F as <- <-;reflexivity.
Qed.
Definition expansion_charge M:=2+M+8*(M+1)^4*M.
Theorem expand_work k w (x : configuration k) M : nodes (root x)<=M ->
  snd (expand w x)<=expansion_charge M.
Proof.
  destruct x as [n z t];cbn [expand root];intro HM.
  pose proof (WeakHeadStepExecution.run_work w _ t) as HW;pose proof (address_nodes _ _ z t) as HZ.
  destruct (WeakHeadStepExecution.run t w) as [[q|] c] eqn:E;cbn [fst snd] in HW|-*.
  - pose proof (step_mass_source _ q) as HQ.
    rewrite (WeakHeadStepExecution.run_source w _ t q ltac:(rewrite E;reflexivity)) in HQ.
    pose proof (step_endpoints_work _ q M ltac:(lia)) as HC.
    unfold expansion_charge;set (F:=8*(M+1)^4) in *;clearbody F;nia.
  - unfold expansion_charge;lia.
Qed.
Theorem expand_available n k (z : zipper n k) t u w : witness_target t w=Some u ->
  exists p,fst (expand w (Focus z t))=Some (p,Focus z u).
Proof.
  intro E;destruct (WeakHeadStepExecution.run_complete w _ t u E) as [p [EP [ES ET]]].
  exists (lift_step z p);unfold expand;rewrite EP,step_endpoints_value,ET;reflexivity.
Qed.

End ScopedQueryMoves.
Print Assumptions ScopedQueryMoves.descend_root.
Print Assumptions ScopedQueryMoves.position_current.
Print Assumptions ScopedQueryMoves.expand_endpoints.
Print Assumptions ScopedQueryMoves.expand_work.
Print Assumptions ScopedQueryMoves.expand_available.
