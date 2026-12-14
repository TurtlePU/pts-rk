(** First low-validity beta experiment: ONLY the linear identity-root slice.
    The shared raw carrier and all its 29 tags are retained. A pair d a is
    interpreted as ((lambda _:source(a).0) source(d)); a is annotation data.
    The checker selects ground tag NZero. This is NOT a checker for arbitrary
    resource typings, general substitution, duplication, or original typing. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq Reduction AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  GuardedTables LowValidityRankPilot.
Import ListNotations.

Module ResourceBetaIdentityPilot.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module GT := GuardedTables.GuardedTables.
Module G4 := LowValidityRankPilot.LowValidityRankPilot.

Definition C := NClosed IC.carrier.
Definition B := NClosed GT.boolean.
Definition Node d a := napps (NClosed IC.pair) [d;a].
Definition Gen d := NApp (NClosed G4.gen) d.
Definition checker := close
  (nlams [(0,C);(90,NSort 0);(91,NVar 90);(92,NVar 90)]
    (napps (NVar 0) ([NVar 90] ++
      map (fun t => NVar (if Nat.eqb (IC.tag_number t) 0 then 91 else 92)) IC.tags ++
      [nlams [(201,NVar 90);(202,NVar 90)] (NVar 201)]))) eq_refl.
Definition Check d := NApp (NClosed checker) d.
Definition Valid d := napps (Check d) [NSort 1;NClosed Top;NClosed Bottom].
Definition validity := close (NLam 0 C (Valid (NVar 0))) eq_refl.
Theorem checker_typed : Typed ε checker (Arrow IC.carrier GT.boolean).
Proof. RkCheck.certify_with 256. Qed.
Theorem validity_sorted : Typed ε validity (Arrow IC.carrier (𝓤 1)).
Proof. RkCheck.certify_with 256. Qed.

(** Neither endpoint changes validity format. These actual terms handle
    arbitrary typed raw inputs; no canonicity or validity of a is assumed. *)
Definition forward_type := close (npis [(0,C);(1,C)]
  (nArrow (Valid(Node(NVar 0)(NVar 1))) (Valid(NVar 0)))) eq_refl.
Definition inverse_type := close (npis [(0,C);(1,C)]
  (nArrow (Valid(NVar 0)) (Valid(Node(NVar 0)(NVar 1))))) eq_refl.
Definition forward := close (nlams [(0,C);(1,C);
  (2,Valid(Node(NVar 0)(NVar 1)))] (NVar 2)) eq_refl.
Definition inverse := close (nlams [(0,C);(1,C);(2,Valid(NVar 0))]
  (NVar 2)) eq_refl.
Theorem forward_type_sorted : Typed ε forward_type (𝓤 3).
Proof. RkCheck.certify_with 256. Qed.
Theorem inverse_type_sorted : Typed ε inverse_type (𝓤 3).
Proof. RkCheck.certify_with 256. Qed.
Theorem forward_typed : Typed ε forward forward_type.
Proof. RkCheck.certify_with 256. Qed.
Theorem inverse_typed : Typed ε inverse inverse_type.
Proof. RkCheck.certify_with 256. Qed.

(** A raw driver replaces every leaf by d. Every driver is admitted,
    including drivers/checker inputs ending in rejected constant tags.
    Output code and validity have exactly the same representations. *)
Definition iterate := close
  (nlams ([(0,C);(1,C)] ++ IC.fields)
    (napps (NVar 0) ([NVar 90] ++
      map (fun _ : tag => IC.dispatch (NVar 1)) IC.tags ++ [NVar 91]))) eq_refl.
Definition Iter c d := napps (NClosed iterate) [c;d].
Theorem iterate_typed : Typed ε iterate (Arrow IC.carrier (Arrow IC.carrier IC.carrier)).
Proof. RkCheck.certify_with 512. Qed.

Definition iteration_args := [(0,C);(1,C);(2,Gen(NVar 0))].
Definition padded_valid q := nArrow (NClosed G4.unit3) (Valid(Iter q (NVar 1))).
Definition iteration_motive := NLam 201 C (padded_valid(NVar 201)).
Definition iteration_atom := NLam 210 (NClosed G4.unit3) (NVar 3).
Definition iteration_pair := nlams [(201,C);(202,C);
  (206,padded_valid(NVar 201));(207,padded_valid(NVar 202));
  (210,NClosed G4.unit3)] (NApp(NVar 206)(NVar 210)).
Definition iteration_type := close (npis (iteration_args ++ [(3,Valid(NVar 1))])
  (Valid(Iter(NVar 0)(NVar 1)))) eq_refl.
Definition iteration := close (nlams (iteration_args ++ [(3,Valid(NVar 1))])
  (NApp (napps (NVar 2) ([iteration_motive] ++
    map (fun _ : tag => iteration_atom) IC.tags ++ [iteration_pair]))
    (NClosed G4.star3))) eq_refl.
Theorem iteration_type_sorted : Typed ε iteration_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem iteration_typed : Typed ε iteration iteration_type.
Proof. RkCheck.certify_with 1024. Qed.

Definition padded_inverse q := nArrow (NClosed G4.unit3)
  (nArrow (Valid(Iter q (NVar 1))) (Valid(NVar 1))).
Definition inverse_motive := NLam 201 C (padded_inverse(NVar 201)).
Definition inverse_atom := nlams [(210,NClosed G4.unit3);(211,Valid(NVar 1))] (NVar 211).
Definition inverse_pair := nlams [(201,C);(202,C);
  (206,padded_inverse(NVar 201));(207,padded_inverse(NVar 202));
  (210,NClosed G4.unit3);(211,Valid(Iter(Node(NVar 201)(NVar 202))(NVar 1)))]
  (napps(NVar 206)[NVar 210;NVar 211]).
Definition iteration_inverse_type := close (npis iteration_args
  (nArrow(Valid(Iter(NVar 0)(NVar 1)))(Valid(NVar 1)))) eq_refl.
Definition iteration_inverse := close (nlams iteration_args
  (NApp (napps (NVar 2) ([inverse_motive] ++
    map (fun _ : tag => inverse_atom) IC.tags ++ [inverse_pair]))
    (NClosed G4.star3))) eq_refl.
Theorem iteration_inverse_type_sorted : Typed ε iteration_inverse_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem iteration_inverse_typed : Typed ε iteration_inverse iteration_inverse_type.
Proof. RkCheck.certify_with 1024. Qed.

(** Replenish generation at the SAME rank by opening the output witness
    before folding. No Gen4 proposition is put inside a Gen4 motive. *)
Definition generated_motive := NLam 201 C (NApp(NVar 200)(Iter(NVar 201)(NVar 1))).
(** The base result is an eta EXPANSION of the seed, not beta-equal to
    an arbitrary seed. A second structural fold constructs its generation;
    no eta rule or unrestricted Church-function equality is used. *)
Definition Eta q := Iter (NClosed(IC.atom NZero)) q.
Definition rebuilt_motive := NLam 201 C (NApp(NVar 200)(Eta(NVar 201))).
Definition rebuilt_pair := nlams [(201,C);(202,C);
  (206,NApp(NVar 200)(Eta(NVar 201)));
  (207,NApp(NVar 200)(Eta(NVar 202)))]
  (napps(NVar 205)[Eta(NVar 201);Eta(NVar 202);NVar 206;NVar 207]).
Definition generated_atom := napps(NVar 3)([rebuilt_motive] ++
  map(fun t => NVar(300+IC.tag_number t)) IC.tags ++ [rebuilt_pair]).
Definition generated_pair := nlams [(201,C);(202,C);
  (206,NApp(NVar 200)(Iter(NVar 201)(NVar 1)));
  (207,NApp(NVar 200)(Iter(NVar 202)(NVar 1)))]
  (napps(NVar 205)[Iter(NVar 201)(NVar 1);Iter(NVar 202)(NVar 1);NVar 206;NVar 207]).
Definition generation_type := close (npis (iteration_args ++ [(3,Gen(NVar 1))])
  (Gen(Iter(NVar 0)(NVar 1)))) eq_refl.
Definition generation := close (nlams (iteration_args ++ [(3,Gen(NVar 1))] ++ G4.gen_fields)
  (NApp (NLam 220 (NApp(NVar 200)(Eta(NVar 1)))
    (napps(NVar 2)([generated_motive] ++
      map(fun _ : tag => NVar 220) IC.tags ++ [generated_pair])))
    generated_atom)) eq_refl.
Theorem generation_type_sorted : Typed ε generation_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem generation_typed : Typed ε generation generation_type.
Proof. RkCheck.certify_with 1024. Qed.

(** Compose two actual transports without changing C, Valid, or Gen4.
    Generation of the inner result is separately supplied by generation_typed. *)
Definition composition_args := [(0,C);(1,C);(2,C);
  (3,Gen(NVar 0));(4,Gen(NVar 1));(5,Valid(NVar 2))].
Definition composition_type := close (npis composition_args
  (Valid(Iter(NVar 0)(Iter(NVar 1)(NVar 2))))) eq_refl.
Definition composition := close (nlams composition_args
  (napps(NClosed iteration)[NVar 0;Iter(NVar 1)(NVar 2);NVar 3;
    napps(NClosed iteration)[NVar 1;NVar 2;NVar 4;NVar 5]])) eq_refl.
Theorem composition_type_sorted : Typed ε composition_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem composition_typed : Typed ε composition composition_type.
Proof. RkCheck.certify_with 1024. Qed.

(** Re-enter with a transformed DRIVER: the actual generation result,
    not a supplied successor guard, is fed to the same iteration program. *)
Definition reentry_args := [(0,C);(1,C);(2,C);
  (3,Gen(NVar 0));(4,Gen(NVar 1));(5,Valid(NVar 2))].
Definition reentry_type := close (npis reentry_args
  (Valid(Iter(Iter(NVar 0)(NVar 1))(NVar 2)))) eq_refl.
Definition reentry := close (nlams reentry_args
  (napps(NClosed iteration)[Iter(NVar 0)(NVar 1);NVar 2;
    napps(NClosed generation)[NVar 0;NVar 1;NVar 3;NVar 4];NVar 5])) eq_refl.
Theorem reentry_type_sorted : Typed ε reentry_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem reentry_typed : Typed ε reentry reentry_type.
Proof. RkCheck.certify_with 1024. Qed.

(** Independent raw semantics: every Pair is exactly a one-use identity
    redex; its second field is retained as the original lambda annotation. *)
Fixpoint subject (d : code) : closed_term :=
  match d with
  | Atom t => 𝓤 (IC.tag_number t)
  | Pair p a => app (lam (subject a) (var fzero)) (subject p)
  end.
Theorem subject_root_beta p a : subject(Pair p a) →ᵝ subject p.
Proof. change (app (lam (subject a) (var fzero)) (subject p) →ᵝ subject p).
  replace (subject p) with (subst (var fzero) (subject p)) at 2 by reflexivity.
  constructor. Qed.
Fixpoint accepted (d : code) : bool :=
  match d with Atom t => Nat.eqb (IC.tag_number t) 0 | Pair p _ => accepted p end.
Fixpoint fill (d x : code) : code :=
  match d with Atom _ => x | Pair a b => Pair (fill a x) (fill b x) end.
Theorem fill_acceptance d x : accepted(fill d x)=accepted x.
Proof. induction d; cbn; auto. Qed.
Theorem root_acceptance p a : accepted(Pair p a)=accepted p.
Proof. reflexivity. Qed.
Theorem rejected_leaf t : t<>NZero -> accepted(Atom t)=false.
Proof. destruct t; cbn; intuition. Qed.
Theorem filled_size d x : code_size(fill d x) <= code_size d * code_size x.
Proof. induction d; cbn; [lia|].
  assert (0<code_size x) by (destruct x; cbn; lia). nia. Qed.

(** Exact correspondence with the native data functions. Atom output for an
    arbitrary Church seed is only its eta expansion; constructor cases below
    prove the canonical statement without adding eta conversion. *)
Definition check_at {n} (d:Term nat n) := app(lift_closed checker)d.
Definition iter_at {n} (c d:Term nat n) := app(app(lift_closed iterate)c)d.
Lemma check_atom_beta t : check_at(IC.atom t) =ᵝ GT.point(Nat.eqb(IC.tag_number t)0).
Proof. destruct t; apply(RkEval.convert_equal_sound 512); vm_compute; reflexivity. Qed.
Lemma check_pair_schema :
  check_at(IC.PairTerm (@var nat 2 (fsucc fzero)) (var fzero)) =ᵝ
  check_at(var(fsucc fzero)).
Proof. apply(RkEval.convert_equal_sound 512); vm_compute; reflexivity. Qed.
Lemma check_pair_beta (a b:closed_term) :
  check_at(IC.PairTerm a b) =ᵝ check_at a.
Proof.
  pose proof(replace_equiv(fin_match b(fin_match a(fun i:Fin 0=>match i with end)))
    _ _ check_pair_schema) as H.
  unfold check_at,IC.PairTerm in H; structural_substitution_in H; exact H.
Qed.
Theorem checker_quote_beta d : app checker(IC.quote d) =ᵝ GT.point(accepted d).
Proof.
  induction d as[t|a IHa b IHb]; cbn[IC.quote accepted].
  - exact(check_atom_beta t).
  - etransitivity; [exact(check_pair_beta(IC.quote a)(IC.quote b))|exact IHa].
Qed.
Lemma iter_atom_eta_schema t :
  iter_at(lift_closed(IC.atom t))(@var nat 1 fzero) =ᵝ
  iter_at(lift_closed(IC.atom NZero))(var fzero).
Proof. destruct t; apply(RkEval.convert_equal_sound 512); vm_compute; reflexivity. Qed.
Lemma iter_zero_atom_beta t : iter_at(IC.atom NZero)(IC.atom t) =ᵝ IC.atom t.
Proof. destruct t; apply(RkEval.convert_equal_sound 512); vm_compute; reflexivity. Qed.
Lemma iter_zero_pair_schema :
  iter_at(lift_closed(IC.atom NZero))(IC.PairTerm (@var nat 2(fsucc fzero))(var fzero)) =ᵝ
  IC.PairTerm(var(fsucc fzero))(var fzero).
Proof. apply(RkEval.convert_equal_sound 512); vm_compute; reflexivity. Qed.
Lemma iter_zero_pair_beta (a b:closed_term) :
  iter_at(IC.atom NZero)(IC.PairTerm a b) =ᵝ IC.PairTerm a b.
Proof.
  pose proof(replace_equiv(fin_match b(fin_match a(fun i:Fin 0=>match i with end)))
    _ _ iter_zero_pair_schema) as H.
  unfold iter_at,IC.PairTerm in H; structural_substitution_in H; exact H.
Qed.
Lemma iter_atom_quote_beta t d : iter_at(IC.atom t)(IC.quote d) =ᵝ IC.quote d.
Proof.
  pose proof(replace_equiv(fun _:Fin 1=>IC.quote d)_ _(iter_atom_eta_schema t)) as H.
  unfold iter_at in H; structural_substitution_in H.
  etransitivity; [exact H|].
  destruct d as[u|a b]; cbn[IC.quote];
    [exact(iter_zero_atom_beta u)|exact(iter_zero_pair_beta(IC.quote a)(IC.quote b))].
Qed.
Lemma iter_pair_schema :
  iter_at(IC.PairTerm (@var nat 3(fsucc(fsucc fzero)))(var(fsucc fzero)))(var fzero) =ᵝ
  IC.PairTerm(iter_at(var(fsucc(fsucc fzero)))(var fzero))
    (iter_at(var(fsucc fzero))(var fzero)).
Proof. apply(RkEval.convert_equal_sound 512); vm_compute; reflexivity. Qed.
Lemma iter_pair_beta (a b d:closed_term) :
  iter_at(IC.PairTerm a b)d =ᵝ IC.PairTerm(iter_at a d)(iter_at b d).
Proof.
  pose proof(replace_equiv(fin_match d(fin_match b(fin_match a(fun i:Fin 0=>match i with end))))
    _ _ iter_pair_schema) as H.
  unfold iter_at,IC.PairTerm in H; structural_substitution_in H; exact H.
Qed.
Theorem iterate_quote_beta c d :
  app(app iterate(IC.quote c))(IC.quote d) =ᵝ IC.quote(fill c d).
Proof.
  induction c as[t|a IHa b IHb]; cbn[IC.quote fill].
  - exact(iter_atom_quote_beta t d).
  - etransitivity; [exact(iter_pair_beta(IC.quote a)(IC.quote b)(IC.quote d))|].
    unfold IC.PairTerm; rewrite !lift_closed_zero.
    apply beta_app; [apply beta_app; [reflexivity|exact IHa]|exact IHb].
Qed.
Theorem filled_subject_forward c d : reduces_to nat 0 (subject(fill c d)) (subject d).
Proof.
  induction c as[t|a IHa b IHb]; cbn[fill]; [reflexivity|].
  eapply rtc_step; [apply subject_root_beta|exact IHa].
Qed.
Theorem all_inputs_generated d :
  Typed ε (IC.quote d) IC.carrier /\
  Typed ε (G4.generation4 d) (app G4.gen(IC.quote d)).
Proof. apply G4.all_raw_codes_generated. Qed.
Theorem generated_rejected_leaf t : t<>NZero ->
  Typed ε (G4.generation4(Atom t))(app G4.gen(IC.quote(Atom t))) /\
  app checker(IC.quote(Atom t)) =ᵝ GT.point false.
Proof. intro H; split; [apply G4.generation4_typed|].
  rewrite <-(rejected_leaf t H); apply checker_quote_beta. Qed.

(** The deliberately restricted one-use resource judgment. The sole beta
    rule consumes its one premise once and ignores only the lambda annotation.
    It is not a presentation of the full multiset resource type system. *)
Inductive IdentityResource : nat -> closed_term -> Prop :=
| resource_constant k : IdentityResource k (𝓤 k)
| resource_identity k a m : IdentityResource k m ->
    IdentityResource k (app(lam a(var fzero))m).
Theorem accepted_resource d : accepted d=true <-> IdentityResource 0 (subject d).
Proof.
  induction d as[t|p IH a IHa]; cbn[accepted subject].
  - rewrite Nat.eqb_eq; split; [intro H; rewrite H; constructor|].
    intro H; inversion H; reflexivity.
  - split; [intro H; constructor; apply IH,H|].
    intro H; inversion H; subst; apply IH; assumption.
Qed.

(** This explicit counterexample prevents reusing the left-projection
    checker as a two-premise resource-application checker. *)
Theorem not_two_premise_checker :
  ~ (forall d a, accepted(Pair d a)=true -> accepted a=true).
Proof. intro H; specialize(H(Atom NZero)(Atom POne)eq_refl); discriminate. Qed.

End ResourceBetaIdentityPilot.
Print Assumptions ResourceBetaIdentityPilot.checker_typed.
Print Assumptions ResourceBetaIdentityPilot.validity_sorted.
Print Assumptions ResourceBetaIdentityPilot.forward_typed.
Print Assumptions ResourceBetaIdentityPilot.inverse_typed.
Print Assumptions ResourceBetaIdentityPilot.iteration_typed.
Print Assumptions ResourceBetaIdentityPilot.iteration_inverse_typed.
Print Assumptions ResourceBetaIdentityPilot.generation_typed.

Print Assumptions ResourceBetaIdentityPilot.checker_quote_beta.
Print Assumptions ResourceBetaIdentityPilot.iterate_quote_beta.
Print Assumptions ResourceBetaIdentityPilot.filled_subject_forward.
Print Assumptions ResourceBetaIdentityPilot.accepted_resource.

Print Assumptions ResourceBetaIdentityPilot.composition_typed.

Print Assumptions ResourceBetaIdentityPilot.reentry_typed.
Print Assumptions ResourceBetaIdentityPilot.not_two_premise_checker.
