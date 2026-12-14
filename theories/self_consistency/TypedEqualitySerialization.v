(** Finite-alphabet serialization for the explicit typed-equality candidate.
    Scope parsing is independent of proof acceptance. Equality conversion uses
    the existing CConversion tag in the equality grammar; no carrier tag or
    original PTS constructor changes. The raw erasure compiler is external Rocq
    code, not yet a PTS program or an arithmetic proof predicate. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Preservation.
From PTSrk.SelfConsistency Require Import StructuralCodes CertificateSerialization
  TypedEqualityCertificates.

Module TypedEqualitySerialization.
Import TypedEqualityCertificates.TypedEqualityCertificates.

Fixpoint encode_certificate {n} (p : Certificate n) : code :=
  match p with
  | SortRule r => Pair (Atom CSort) (encode_nat r)
  | VariableRule i A => Pair (Atom CVar) (Pair (encode_nat (fin_number i)) (encode_term A))
  | ProductRule A B a b p q => Pair (Atom CProduct) (Pair (encode_term A) (Pair (encode_term B) (Pair (encode_nat a) (Pair (encode_nat b) (Pair (encode_certificate p) (encode_certificate q))))))
  | AbstractionRule A t B r p q => Pair (Atom CAbstraction) (Pair (encode_term A) (Pair (encode_term t) (Pair (encode_term B) (Pair (encode_nat r) (Pair (encode_certificate p) (encode_certificate q))))))
  | ApplicationRule f u A B p q => Pair (Atom CApplication) (Pair (encode_term f) (Pair (encode_term u) (Pair (encode_term A) (Pair (encode_term B) (Pair (encode_certificate p) (encode_certificate q))))))
  | ConversionRule t A B r p q e => Pair (Atom CConversion) (Pair (encode_term t) (Pair (encode_term A) (Pair (encode_term B) (Pair (encode_nat r) (Pair (encode_certificate p) (Pair (encode_certificate q) (encode_equality e)))))))
  end
with encode_equality {n} (e : Equality n) : code :=
  match e with
  | Refl p => Pair (Atom ERefl) (encode_certificate p)
  | TypedStep s A p q => Pair (Atom EReduce)
      (Pair (CertificateSerialization.encode_step s)
        (Pair (encode_term A) (Pair (encode_certificate p) (encode_certificate q))))
  | Symmetry p => Pair (Atom ESym) (encode_equality p)
  | Transitivity p q => Pair (Atom ETrans) (Pair (encode_equality p) (encode_equality q))
  | EqConvert B r p q => Pair (Atom CConversion)
      (Pair (encode_term B) (Pair (encode_nat r) (Pair (encode_equality p) (encode_equality q))))
  end.

Fixpoint decode_certificate (c : code) (n : nat) : option (Certificate n) :=
  match c with
  | Pair (Atom CSort) (r) =>
      r <- decode_nat r ;;
      Some (SortRule r)
  | Pair (Atom CVar) (Pair (i) (A)) =>
      i <- decode_nat i ;; i <- decode_fin (n) i ;;
      A <- decode_term A (n) ;;
      Some (VariableRule i A)
  | Pair (Atom CProduct) (Pair (A) (Pair (B) (Pair (a) (Pair (b) (Pair (p) (q)))))) =>
      A <- decode_term A (n) ;;
      B <- decode_term B (S n) ;;
      a <- decode_nat a ;;
      b <- decode_nat b ;;
      p <- decode_certificate p (n) ;;
      q <- decode_certificate q (S n) ;;
      Some (ProductRule A B a b p q)
  | Pair (Atom CAbstraction) (Pair (A) (Pair (t) (Pair (B) (Pair (r) (Pair (p) (q)))))) =>
      A <- decode_term A (n) ;;
      t <- decode_term t (S n) ;;
      B <- decode_term B (S n) ;;
      r <- decode_nat r ;;
      p <- decode_certificate p (n) ;;
      q <- decode_certificate q (S n) ;;
      Some (AbstractionRule A t B r p q)
  | Pair (Atom CApplication) (Pair (f) (Pair (u) (Pair (A) (Pair (B) (Pair (p) (q)))))) =>
      f <- decode_term f (n) ;;
      u <- decode_term u (n) ;;
      A <- decode_term A (n) ;;
      B <- decode_term B (S n) ;;
      p <- decode_certificate p (n) ;;
      q <- decode_certificate q (n) ;;
      Some (ApplicationRule f u A B p q)
  | Pair (Atom CConversion) (Pair (t) (Pair (A) (Pair (B) (Pair (r) (Pair (p) (Pair (q) (e))))))) =>
      t <- decode_term t (n) ;;
      A <- decode_term A (n) ;;
      B <- decode_term B (n) ;;
      r <- decode_nat r ;;
      p <- decode_certificate p (n) ;;
      q <- decode_certificate q (n) ;;
      e <- decode_equality e (n) ;;
      Some (ConversionRule t A B r p q e)
  | _ => None
  end
with decode_equality (c : code) (n : nat) : option (Equality n) :=
  match c with
  | Pair (Atom ERefl) p => p <- decode_certificate p n ;; Some (Refl p)
  | Pair (Atom EReduce) (Pair s (Pair A (Pair p q))) =>
      s <- CertificateSerialization.decode_step s n ;;
      A <- decode_term A n ;;
      p <- decode_certificate p n ;; q <- decode_certificate q n ;;
      Some (TypedStep s A p q)
  | Pair (Atom ESym) p => p <- decode_equality p n ;; Some (Symmetry p)
  | Pair (Atom ETrans) (Pair p q) =>
      p <- decode_equality p n ;; q <- decode_equality q n ;;
      Some (Transitivity p q)
  | Pair (Atom CConversion) (Pair B (Pair r (Pair p q))) =>
      B <- decode_term B n ;; r <- decode_nat r ;;
      p <- decode_equality p n ;; q <- decode_equality q n ;;
      Some (EqConvert B r p q)
  | _ => None
  end.

Theorem certificate_equality_roundtrip :
  (forall n (p : Certificate n), decode_certificate (encode_certificate p) n = Some p) /\
  (forall n (e : Equality n), decode_equality (encode_equality e) n = Some e).
Proof.
  apply certificate_equality_mutual; intros;
    cbn [encode_certificate encode_equality decode_certificate decode_equality];
    repeat first [rewrite term_roundtrip | rewrite nat_roundtrip | rewrite fin_roundtrip |
      rewrite CertificateSerialization.step_roundtrip |
      match goal with H : _ = Some _ |- _ => rewrite H end | progress cbn [bind]];
    reflexivity.
Qed.
Theorem certificate_roundtrip {n} (p : Certificate n) :
  decode_certificate (encode_certificate p) n = Some p.
Proof. apply certificate_equality_roundtrip. Qed.
Theorem equality_roundtrip {n} (e : Equality n) :
  decode_equality (encode_equality e) n = Some e.
Proof. apply certificate_equality_roundtrip. Qed.
Theorem certificate_encoding_injective {n} (p q : Certificate n) :
  encode_certificate p = encode_certificate q -> p = q.
Proof.
  intro H; pose proof (certificate_roundtrip p) as E.
  rewrite H, certificate_roundtrip in E; now injection E.
Qed.
Theorem equality_encoding_injective {n} (p q : Equality n) :
  encode_equality p = encode_equality q -> p = q.
Proof.
  intro H; pose proof (equality_roundtrip p) as E.
  rewrite H, equality_roundtrip in E; now injection E.
Qed.

Fixpoint encode_context {n} (c : ContextCode n) : code :=
  match c with
  | EmptyContext => Atom GEmpty
  | ExtendContext c r p => Pair (Atom GExtend)
      (Pair (encode_context c) (Pair (encode_nat r) (encode_certificate p)))
  end.

Fixpoint decode_context (c : code) (n : nat) : option (ContextCode n) :=
  match c with
  | Atom GEmpty => match n as k return option (ContextCode k) with
      0 => Some EmptyContext | S _ => None end
  | Pair (Atom GExtend) (Pair c (Pair r p)) =>
      match n as k return option (ContextCode k) with
      | 0 => None
      | S k => c <- decode_context c k ;; r <- decode_nat r ;;
          p <- decode_certificate p k ;; Some (ExtendContext c r p)
      end
  | _ => None
  end.

Theorem context_roundtrip {n} (c : ContextCode n) :
  decode_context (encode_context c) n = Some c.
Proof.
  induction c; cbn [encode_context decode_context];
    repeat first [rewrite IHc | rewrite nat_roundtrip | rewrite certificate_roundtrip |
      progress cbn [bind]]; reflexivity.
Qed.

Definition packed_input := sigT (fun n => (ContextCode n * Certificate n)%type).
Definition encode_input {n} (c : ContextCode n) (p : Certificate n) : code :=
  Pair (Atom Input) (Pair (encode_nat n) (Pair (encode_context c) (encode_certificate p))).
Definition decode_input (q : code) : option packed_input :=
  match q with
  | Pair (Atom Input) (Pair n (Pair c p)) =>
      n <- decode_nat n ;; c <- decode_context c n ;; p <- decode_certificate p n ;;
      Some (existT _ n (c,p))
  | _ => None
  end.

Theorem input_roundtrip {n} (c : ContextCode n) (p : Certificate n) :
  decode_input (encode_input c p) = Some (existT _ n (c,p)).
Proof.
  unfold encode_input, decode_input; rewrite nat_roundtrip; cbn [bind].
  rewrite context_roundtrip; cbn [bind]; rewrite certificate_roundtrip; reflexivity.
Qed.

Definition raw_check (q : code) : bool :=
  match decode_input q with
  | Some (existT _ n (c,p)) => context_check c && check (context c) p
  | None => false
  end.

Theorem raw_check_encoding {n} (c : ContextCode n) (p : Certificate n) :
  raw_check (encode_input c p) = (context_check c && check (context c) p).
Proof. unfold raw_check; rewrite input_roundtrip; reflexivity. Qed.


(** Translate every successfully parsed input, including rejected proofs. *)
Definition raw_erase_input (q : code) : option code :=
  match decode_input q with
  | Some (existT _ n (c,p)) => Some
      (CertificateSerialization.encode_input (erase_context c) (erase p))
  | None => None
  end.
Theorem raw_erase_input_encoding {n} (c : ContextCode n) (p : Certificate n) :
  raw_erase_input (encode_input c p) = Some
    (CertificateSerialization.encode_input (erase_context c) (erase p)).
Proof. unfold raw_erase_input; now rewrite input_roundtrip. Qed.
Theorem raw_erasure_checked q : raw_check q = true ->
  exists out, raw_erase_input q = Some out /\
    CertificateSerialization.raw_check out = true.
Proof.
  unfold raw_check, raw_erase_input.
  destruct (decode_input q) as [[n [c p]]|]; [|discriminate].
  rewrite andb_true_iff; intros [HC HP]; eexists; split; [reflexivity|].
  rewrite CertificateSerialization.raw_check_encoding, andb_true_iff; split.
  - now apply context_erasure_checked.
  - rewrite erase_context_exact; now apply certificate_erasure_checked.
Qed.

Definition raw_bottom_check (q : code) : bool :=
  match decode_certificate q 0 with Some p => accepts_bottom p | None => false end.
Definition raw_erase_bottom (q : code) : option code :=
  match decode_certificate q 0 with
  | Some p => Some (CertificateSerialization.encode_certificate (erase p))
  | None => None
  end.
Theorem raw_bottom_encoding (p : Certificate 0) :
  raw_bottom_check (encode_certificate p) = accepts_bottom p.
Proof. unfold raw_bottom_check; now rewrite certificate_roundtrip. Qed.
Theorem raw_erase_bottom_encoding (p : Certificate 0) :
  raw_erase_bottom (encode_certificate p) =
    Some (CertificateSerialization.encode_certificate (erase p)).
Proof. unfold raw_erase_bottom; now rewrite certificate_roundtrip. Qed.
Theorem raw_bottom_erasure_checked q : raw_bottom_check q = true ->
  exists out, raw_erase_bottom q = Some out /\
    CertificateSerialization.raw_bottom_check out = true.
Proof.
  unfold raw_bottom_check, raw_erase_bottom.
  destruct (decode_certificate q 0) as [p|]; [|discriminate].
  intro HP; eexists; split; [reflexivity|].
  rewrite CertificateSerialization.raw_bottom_encoding; now apply bottom_erasure_accepted.
Qed.
Theorem raw_bottom_sound q : raw_bottom_check q = true ->
  exists t, @typ nat RankSorts 0 ε t NativeProofCodes.NativeProofCodes.Bottom.
Proof.
  intro H; destruct (raw_bottom_erasure_checked q H) as [out [_ HC]].
  exact (CertificateSerialization.raw_bottom_sound out HC).
Qed.

End TypedEqualitySerialization.
Print Assumptions TypedEqualitySerialization.certificate_equality_roundtrip.
Print Assumptions TypedEqualitySerialization.certificate_encoding_injective.
Print Assumptions TypedEqualitySerialization.equality_encoding_injective.
Print Assumptions TypedEqualitySerialization.context_roundtrip.
Print Assumptions TypedEqualitySerialization.input_roundtrip.
Print Assumptions TypedEqualitySerialization.raw_erasure_checked.
Print Assumptions TypedEqualitySerialization.raw_bottom_erasure_checked.
Print Assumptions TypedEqualitySerialization.raw_bottom_sound.
