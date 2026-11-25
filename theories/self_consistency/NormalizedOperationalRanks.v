(** Operational type ranks in the independent auxiliary normal-type system.
    No original typing uniqueness, type stability or normalization theorem is
    imported. These qualitative rank laws precede quantitative descent. *)
From Stdlib Require Import Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import Syntax Context Reduction AbstractRewriting.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import PositiveNormalizationCertificates
  PositiveNormalizationReadback NormalizationReadbackScripts NormalFormAlgebra
  NormalizedTypeJudgments NormalizedTypeViews NormalizedTypeClassifier
  NormalTypeEnvironments RawTypeSubstitution NormalizedTypeReduction.
Module NormalizedOperationalRanks.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationReadback.PositiveNormalizationReadback NormalizationReadbackScripts.NormalizationReadbackScripts
  NormalFormAlgebra.NormalFormAlgebra NormalizedTypeJudgments.NormalizedTypeJudgments
  NormalizedTypeViews.NormalizedTypeViews NormalizedTypeClassifier.NormalizedTypeClassifier
  NormalTypeEnvironments.NormalTypeEnvironments RawTypeSubstitution.RawTypeSubstitution
  NormalizedTypeReduction.NormalizedTypeReduction.
Definition TypeRank {n} (G : Ctx nat n) (t : Term nat n) r :=
  exists T,inhabited (typ G t T) /\ inhabited (typ G T (𝓤 r)).
Theorem rank_exists n (G : Ctx nat n) t T : typ G t T -> exists r,TypeRank G t r.
Proof.
  intro P;destruct (classifier _ _ _ _ P) as [r Q];exists r,T;split;constructor;assumption.
Qed.
Theorem rank_classifier n (G : Ctx nat n) t T r :
  typ G t T -> TypeRank G t r -> inhabited (typ G T (𝓤 r)).
Proof.
  intros P [U [[Q] [C]]];pose proof (type_unique _ _ _ _ _ P Q) as E;subst U;constructor;exact C.
Qed.
Theorem rank_unique n (G : Ctx nat n) t r s : TypeRank G t r -> TypeRank G t s -> r=s.
Proof.
  intros [T [[P] [C]]] HS;destruct (rank_classifier _ _ _ _ _ P HS) as [D].
  eapply grade_unique;eassumption.
Qed.
Theorem rank_reduction n (G : Ctx nat n) t u r : TypeRank G t r ->
  reduces_to nat n t u -> TypeRank G u r.
Proof.
  intros [T [[P] C]] E;exists T;split;[apply steps_preserve with (t:=t);assumption|exact C].
Qed.
Theorem product_rank_positive n (G : Ctx nat n) f A B r :
  typ G f (Π A B) -> TypeRank G f r -> 0<r.
Proof.
  intros P HR;destruct (rank_classifier _ _ _ _ _ P HR) as [Q].
  pose proof (type_normal _ _ _ _ P) as HN;apply andb_true_iff in HN as [HA HB].
  destruct (product_parts _ _ _ _ _ Q HA) as [a b PA PB E];pose proof (Nat.le_max_l (S a) b);lia.
Qed.
Theorem argument_rank n (G : Ctx nat n) f u A B r :
  typ G f (Π A B) -> typ G u A -> TypeRank G f r ->
  exists a,TypeRank G u a /\ a<r.
Proof.
  intros PF PU HR;destruct (rank_classifier _ _ _ _ _ PF HR) as [Q].
  pose proof (type_normal _ _ _ _ PF) as HN;apply andb_true_iff in HN as [HA HB].
  destruct (product_parts _ _ _ _ _ Q HA) as [a b PA PB E].
  exists a;split;[exists A;split;constructor;assumption|pose proof (Nat.le_max_l (S a) b);lia].
Qed.
Theorem application_rank n (G : Ctx nat n) f u T A B r :
  typ G (app f u) T -> typ G f (Π A B) -> TypeRank G f r ->
  exists b,TypeRank G (app f u) b /\ b<=r.
Proof.
  intros PT PF HR;destruct (rank_classifier _ _ _ _ _ PF HR) as [Q].
  destruct (application_classifier _ _ _ _ _ _ _ _ PT PF Q) as [b PB Hb].
  exists b;split;[exists T;split;constructor;assumption|exact Hb].
Qed.
Theorem application_rank_le_function n (G : Ctx nat n) f u T A B r s :
  typ G (app f u) T -> typ G f (Π A B) ->
  TypeRank G (app f u) r -> TypeRank G f s -> r<=s.
Proof.
  intros PT PF HR HS;destruct (application_rank _ _ _ _ _ _ _ _ PT PF HS) as [b [HB HE]].
  pose proof (rank_unique _ _ _ _ _ HR HB);lia.
Qed.
Theorem lambda_rank_inputs n (G : Ctx nat n) Ann body A B r :
  typ G (lam Ann body) (Π A B) -> TypeRank G (lam Ann body) r ->
  inhabited (LambdaInputs n G Ann body A B (r-1)).
Proof.
  intros PF HR;destruct (rank_classifier _ _ _ _ _ PF HR) as [Q].
  pose proof (product_rank_positive _ _ _ _ _ _ PF HR) as HP.
  constructor;apply lambda_inputs with (s:=r);try assumption;lia.
Qed.

Theorem rank_raw_replacement q k n (G : Ctx nat k) (D : Ctx nat n) sigma tau ds t r :
  wf D -> RawEnvironment q G D sigma tau ds -> TypeRank G t r ->
  TypeRank D (replace sigma t) r.
Proof.
  intros WD EE [T [[PT] [PC]]].
  destruct (raw_substitution _ _ _ _ PT q _ _ _ _ _ WD EE) as [V [EV [PV]]].
  destruct (raw_substitution _ _ _ _ PC q _ _ _ _ _ WD EE) as [W [EW [PW]]].
  change (Some (𝓤 r)=Some W) in EW;injection EW as <-.
  pose proof (transported_readback q _ _ (quote T) T T sigma tau ds V
    (proj2 (quote_normal _ _ (type_normal _ _ _ _ PT)))
    (raw_environment_reads _ _ _ _ _ _ EE) EV) as ER.
  destruct (readback_preserves _ _ _ _ _ _ PW ER) as [PN].
  exists V;split;constructor;assumption.
Qed.
End NormalizedOperationalRanks.
Print Assumptions NormalizedOperationalRanks.rank_unique.
Print Assumptions NormalizedOperationalRanks.argument_rank.
Print Assumptions NormalizedOperationalRanks.application_rank_le_function.
Print Assumptions NormalizedOperationalRanks.lambda_rank_inputs.
Print Assumptions NormalizedOperationalRanks.rank_raw_replacement.
