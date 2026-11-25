(** Executable extraction of main typing premises after conversion peeling.
    Every returned scope is the actual original binder context. Its context
    plus retained typing structure is strictly smaller at each descent. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.NormalizationComplexity Require Import Bounds.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateMass CertificateRankBounds
  CertificateStructureMass CertificateHereditaryCache CertificatePayloadCache
  CertificateSkeletonViews CertificateSkeletonEndpointCost CertificateSkeletonReady.

Module CertificateScopedFocus.
Import NativeProofCodes.NativeProofCodes CertificateMass.CertificateMass CertificateRankBounds.CertificateRankBounds
  CertificateStructureMass.CertificateStructureMass CertificateHereditaryCache.CertificateHereditaryCache
  CertificatePayloadCache.CertificatePayloadCache CertificateSkeletonViews.CertificateSkeletonViews
  CertificateSkeletonEndpointCost.CertificateSkeletonEndpointCost CertificateSkeletonReady.CertificateSkeletonReady.

Inductive place : Type :=
| Place {n : nat} : Ctx nat n -> Certificate n -> place.
Definition place_mass x := match x with Place G p=>context_mass G+structure_mass p end.
Definition place_full_mass x := match x with Place G p=>context_mass G+certificate_mass p end.
Definition place_rank x := match x with Place G p=>Nat.max (context_rank G) (certificate_rank p) end.
Definition place_checked x := match x with Place G p=>check G p=true end.
Definition place_ready x := match x with Place _ p=>ready p end.

(** false selects the first premise, true the second. Classifier payloads
    are queried separately; the original producer ignores those branches. *)
Definition child (side : bool) {n} (G : Ctx nat n) (p : Certificate n) : option place :=
  match p in Certificate k return Ctx nat k->option place with
  | ProductRule A _ _ _ p q|AbstractionRule A _ _ _ p q=>
      fun G=>Some (if side then Place (G & A) q else Place G p)
  | ApplicationRule _ _ _ _ p q=>fun G=>Some (if side then Place G q else Place G p)
  | _=>fun _=>None
  end G.
Definition descend side x : option place*nat :=
  match x with Place G p=>let h:=head_run p in (child side G (fst h),2+snd h) end.
Fixpoint locate (path : list bool) (x : place) : option place*nat :=
  match path with
  | Datatypes.nil=>(Some x,1)
  | Datatypes.cons side path=>let d:=descend side x in
      match fst d with None=>(None,1+snd d)|Some y=>let r:=locate path y in (fst r,1+snd d+snd r) end
  end.

Lemma head_rank n (p : Certificate n) : certificate_rank (head p)<=certificate_rank p.
Proof. induction p; cbn [head certificate_rank maximum fold_right];lia. Qed.
Lemma head_full_mass n (p : Certificate n) : certificate_mass (head p)<=certificate_mass p.
Proof. induction p;cbn [head certificate_mass];lia. Qed.

Theorem descend_work side x : snd (descend side x)<=place_mass x+2.
Proof. destruct x as [n G p];cbn [descend snd place_mass];pose proof (head_work _ p);lia. Qed.
Theorem descend_mass side x y : fst (descend side x)=Some y -> S (place_mass y)<=place_mass x.
Proof.
  destruct x as [n G p];cbn [descend fst place_mass];rewrite head_value.
  pose proof (head_mass _ p) as HP;destruct (head p);cbn [child];intro E;try discriminate.
  all: pose proof (nodes_positive t0).
  all: destruct side;injection E as <-;cbn [place_mass context_mass structure_mass] in *;lia.
Qed.
Theorem descend_full_mass side x y : fst (descend side x)=Some y ->
  S (place_full_mass y)<=place_full_mass x.
Proof.
  destruct x as [n G p];cbn [descend fst place_full_mass];rewrite head_value.
  pose proof (head_full_mass _ p) as HP;destruct (head p);cbn [child];intro E;try discriminate.
  all: pose proof (nodes_positive t0).
  all: destruct side;injection E as <-;cbn [place_full_mass context_mass certificate_mass] in *;lia.
Qed.
Theorem descend_rank side x y : fst (descend side x)=Some y -> place_rank y<=place_rank x.
Proof.
  destruct x as [n G p];cbn [descend fst place_rank];rewrite head_value.
  pose proof (head_rank _ p) as HP;destruct (head p);cbn [child];intro E;try discriminate.
  all: destruct side;injection E as <-;cbn [place_rank context_rank certificate_rank maximum fold_right] in *;lia.
Qed.
Theorem descend_checked side x y : place_checked x -> fst (descend side x)=Some y -> place_checked y.
Proof.
  destruct x as [n G p];cbn [place_checked descend fst];intros HP;rewrite head_value.
  destruct (head_view _ p G HP) as [HH Hrest];destruct (head p);cbn [child];intro E;try discriminate.
  all: destruct side;injection E as <-;cbn [place_checked];
    cbn [check] in HH;repeat rewrite andb_true_iff in HH;tauto.
Qed.
Theorem descend_ready side x y : place_ready x -> fst (descend side x)=Some y -> place_ready y.
Proof.
  destruct x as [n G p];cbn [place_ready descend fst];intros [HC HP];rewrite head_value.
  pose proof (head_core _ _ (cached_core _ _ HC)) as HH;pose proof (head_payloads _ _ HP) as HL.
  destruct (head p);cbn [child];intro E;try discriminate.
  all: destruct side;injection E as <-;unfold place_ready,ready;cbn [core payloads] in HH,HL;tauto.
Qed.

Theorem locate_bounds path : forall x,
  snd (locate path x)<=3*(place_mass x+1)^2 /\
  forall y,fst (locate path x)=Some y ->
    place_mass y+length path<=place_mass x /\ place_rank y<=place_rank x.
Proof.
  induction path as [|side path IH];intros x;cbn [locate length fst snd].
  - split;[cbn [Nat.pow];nia|intros y E;injection E as <-;split;lia].
  - pose proof (descend_work side x) as DW.
    destruct (descend side x) as [[y|] c] eqn:E;cbn [fst snd] in *.
    + assert (EY : fst (descend side x)=Some y) by (rewrite E;reflexivity).
      pose proof (descend_mass side x y EY) as DM;pose proof (descend_rank side x y EY) as DR.
      destruct (IH y) as [HW HB];split.
      * eapply Nat.le_trans with (m:=1+(place_mass x+2)+3*(place_mass y+1)^2);[lia|].
        assert ((place_mass y+1)^2<=place_mass x^2) by (apply Nat.pow_le_mono_l;lia).
        cbn [Nat.pow] in *;nia.
      * intros z ER;destruct (HB z ER);split;lia.
    + split;[cbn [Nat.pow];nia|intros z E';discriminate].
Qed.

Theorem locate_full_mass path : forall x y,fst (locate path x)=Some y ->
  place_full_mass y+length path<=place_full_mass x.
Proof.
  induction path as [|side path IH];intros x y;cbn [locate length fst].
  - intro E;injection E as <-;lia.
  - destruct (fst (descend side x)) as [z|] eqn:E;cbn [fst];[|discriminate].
    intro H;pose proof (IH _ _ H);pose proof (descend_full_mass side x z E);lia.
Qed.

Theorem locate_checked path : forall x y,
  place_checked x -> fst (locate path x)=Some y -> place_checked y.
Proof.
  induction path as [|side path IH];intros x y HX;cbn [locate fst].
  - intro E;injection E as <-;exact HX.
  - destruct (fst (descend side x)) as [z|] eqn:E;cbn [fst];[|discriminate].
    apply IH;exact (descend_checked _ _ _ HX E).
Qed.
Theorem locate_ready path : forall x y,
  place_ready x -> fst (locate path x)=Some y -> place_ready y.
Proof.
  induction path as [|side path IH];intros x y HX;cbn [locate fst].
  - intro E;injection E as <-;exact HX.
  - destruct (fst (descend side x)) as [z|] eqn:E;cbn [fst];[|discriminate].
    apply IH;exact (descend_ready _ _ _ HX E).
Qed.

End CertificateScopedFocus.
Print Assumptions CertificateScopedFocus.descend_checked.
Print Assumptions CertificateScopedFocus.locate_bounds.
Print Assumptions CertificateScopedFocus.locate_full_mass.
Print Assumptions CertificateScopedFocus.locate_checked.
Print Assumptions CertificateScopedFocus.locate_ready.
