(** Frozen typed tree encoding, version 1.

    Every tagged constructor is [Fork (Atom tag) payload].  A payload of one
    field is that field; two or more fields are right-associated [Fork]s in
    declaration order.  Natural fields are [Atom n].  The theory is [Atom i].
    A proof line is an untagged pair of claim and justification.  The empty
    proof is [Atom 0]; a nonempty proof is [Fork line rest].

    All constructor fields are retained, including unused [EABase] fields.
    This encoding is of data, without quotienting axiom instances. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Syntax Hilbert Theories BinaryCodec.
Import ListNotations.
Set Implicit Arguments.

Fixpoint enc_term (x : term) : code_tree :=
  match x with
  | Var x => Fork (Atom 0) (Atom x)
  | Fn0 f => Fork (Atom 1) (Atom f)
  | Fn1 f a => Fork (Atom 2) (Fork (Atom f) (enc_term a))
  | Fn2 f a b => Fork (Atom 3) (Fork (Atom f) (Fork (enc_term a) (enc_term b)))
  end.

Fixpoint dec_term (t : code_tree) : option term :=
  match t with
  | Fork (Atom 0) (Atom x) =>
      Some (Var x)
  | Fork (Atom 1) (Atom f) =>
      Some (Fn0 f)
  | Fork (Atom 2) (Fork (Atom f) a) =>
      match dec_term a with
      | Some a' => Some (Fn1 f a')
      | _ => None
      end
  | Fork (Atom 3) (Fork (Atom f) (Fork a b)) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (Fn2 f a' b')
      | _, _ => None
      end
  | _ => None
  end.

Fixpoint enc_formula (x : formula) : code_tree :=
  match x with
  | Eq a b => Fork (Atom 0) (Fork (enc_term a) (enc_term b))
  | Rel1 r a => Fork (Atom 1) (Fork (Atom r) (enc_term a))
  | Rel2 r a b => Fork (Atom 2) (Fork (Atom r) (Fork (enc_term a) (enc_term b)))
  | Rel3 r a b c => Fork (Atom 3) (Fork (Atom r) (Fork (enc_term a) (Fork (enc_term b) (enc_term c))))
  | Imp p q => Fork (Atom 4) (Fork (enc_formula p) (enc_formula q))
  | Not p => Fork (Atom 5) (enc_formula p)
  | All p => Fork (Atom 6) (enc_formula p)
  end.

Fixpoint dec_formula (t : code_tree) : option formula :=
  match t with
  | Fork (Atom 0) (Fork a b) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (Eq a' b')
      | _, _ => None
      end
  | Fork (Atom 1) (Fork (Atom r) a) =>
      match dec_term a with
      | Some a' => Some (Rel1 r a')
      | _ => None
      end
  | Fork (Atom 2) (Fork (Atom r) (Fork a b)) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (Rel2 r a' b')
      | _, _ => None
      end
  | Fork (Atom 3) (Fork (Atom r) (Fork a (Fork b c))) =>
      match dec_term a, dec_term b, dec_term c with
      | Some a', Some b', Some c' => Some (Rel3 r a' b' c')
      | _, _, _ => None
      end
  | Fork (Atom 4) (Fork p q) =>
      match dec_formula p, dec_formula q with
      | Some p', Some q' => Some (Imp p' q')
      | _, _ => None
      end
  | Fork (Atom 5) p =>
      match dec_formula p with
      | Some p' => Some (Not p')
      | _ => None
      end
  | Fork (Atom 6) p =>
      match dec_formula p with
      | Some p' => Some (All p')
      | _ => None
      end
  | _ => None
  end.

Definition enc_theory (T : theory) : code_tree :=
  Atom (match T with TEA => 0 | TH => 1 | THFinite => 2 | TEASet => 3 | TPred => 4 end).
Definition dec_theory (t : code_tree) : option theory :=
  match t with
  | Atom 0 => Some TEA | Atom 1 => Some TH | Atom 2 => Some THFinite
  | Atom 3 => Some TEASet | Atom 4 => Some TPred | _ => None
  end.

Definition enc_axiom (x : axiom_tag) : code_tree :=
  match x with
  | LK p q => Fork (Atom 0) (Fork (enc_formula p) (enc_formula q))
  | LS p q r => Fork (Atom 1) (Fork (enc_formula p) (Fork (enc_formula q) (enc_formula r)))
  | LC p q => Fork (Atom 2) (Fork (enc_formula p) (enc_formula q))
  | LAllDist p q => Fork (Atom 3) (Fork (enc_formula p) (enc_formula q))
  | LVacuous p => Fork (Atom 4) (enc_formula p)
  | LInstantiate p t => Fork (Atom 5) (Fork (enc_formula p) (enc_term t))
  | LEqRefl a => Fork (Atom 6) (enc_term a)
  | LEqEuclid a b c => Fork (Atom 7) (Fork (enc_term a) (Fork (enc_term b) (enc_term c)))
  | LFn1 f a b => Fork (Atom 8) (Fork (Atom f) (Fork (enc_term a) (enc_term b)))
  | LFn2 f a b c d => Fork (Atom 9) (Fork (Atom f) (Fork (enc_term a) (Fork (enc_term b) (Fork (enc_term c) (enc_term d)))))
  | LRel1 r a b => Fork (Atom 10) (Fork (Atom r) (Fork (enc_term a) (enc_term b)))
  | LRel2 r a b c d => Fork (Atom 11) (Fork (Atom r) (Fork (enc_term a) (Fork (enc_term b) (Fork (enc_term c) (enc_term d)))))
  | LRel3 r a b c d e f => Fork (Atom 12) (Fork (Atom r) (Fork (enc_term a) (Fork (enc_term b) (Fork (enc_term c) (Fork (enc_term d) (Fork (enc_term e) (enc_term f)))))))
  | EABase i a b => Fork (Atom 13) (Fork (Atom i) (Fork (enc_term a) (enc_term b)))
  | EAInd p => Fork (Atom 14) (enc_formula p)
  | HExt a b => Fork (Atom 15) (Fork (enc_term a) (enc_term b))
  | HSep a p => Fork (Atom 16) (Fork (enc_term a) (enc_formula p))
  | HV a b => Fork (Atom 17) (Fork (enc_term a) (enc_term b))
  | HNumeral n => Fork (Atom 18) (Atom n)
  end.

Definition dec_axiom (t : code_tree) : option axiom_tag :=
  match t with
  | Fork (Atom 0) (Fork p q) =>
      match dec_formula p, dec_formula q with
      | Some p', Some q' => Some (LK p' q')
      | _, _ => None
      end
  | Fork (Atom 1) (Fork p (Fork q r)) =>
      match dec_formula p, dec_formula q, dec_formula r with
      | Some p', Some q', Some r' => Some (LS p' q' r')
      | _, _, _ => None
      end
  | Fork (Atom 2) (Fork p q) =>
      match dec_formula p, dec_formula q with
      | Some p', Some q' => Some (LC p' q')
      | _, _ => None
      end
  | Fork (Atom 3) (Fork p q) =>
      match dec_formula p, dec_formula q with
      | Some p', Some q' => Some (LAllDist p' q')
      | _, _ => None
      end
  | Fork (Atom 4) p =>
      match dec_formula p with
      | Some p' => Some (LVacuous p')
      | _ => None
      end
  | Fork (Atom 5) (Fork p t) =>
      match dec_formula p, dec_term t with
      | Some p', Some t' => Some (LInstantiate p' t')
      | _, _ => None
      end
  | Fork (Atom 6) a =>
      match dec_term a with
      | Some a' => Some (LEqRefl a')
      | _ => None
      end
  | Fork (Atom 7) (Fork a (Fork b c)) =>
      match dec_term a, dec_term b, dec_term c with
      | Some a', Some b', Some c' => Some (LEqEuclid a' b' c')
      | _, _, _ => None
      end
  | Fork (Atom 8) (Fork (Atom f) (Fork a b)) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (LFn1 f a' b')
      | _, _ => None
      end
  | Fork (Atom 9) (Fork (Atom f) (Fork a (Fork b (Fork c d)))) =>
      match dec_term a, dec_term b, dec_term c, dec_term d with
      | Some a', Some b', Some c', Some d' => Some (LFn2 f a' b' c' d')
      | _, _, _, _ => None
      end
  | Fork (Atom 10) (Fork (Atom r) (Fork a b)) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (LRel1 r a' b')
      | _, _ => None
      end
  | Fork (Atom 11) (Fork (Atom r) (Fork a (Fork b (Fork c d)))) =>
      match dec_term a, dec_term b, dec_term c, dec_term d with
      | Some a', Some b', Some c', Some d' => Some (LRel2 r a' b' c' d')
      | _, _, _, _ => None
      end
  | Fork (Atom 12) (Fork (Atom r) (Fork a (Fork b (Fork c (Fork d (Fork e f)))))) =>
      match dec_term a, dec_term b, dec_term c, dec_term d, dec_term e, dec_term f with
      | Some a', Some b', Some c', Some d', Some e', Some f' => Some (LRel3 r a' b' c' d' e' f')
      | _, _, _, _, _, _ => None
      end
  | Fork (Atom 13) (Fork (Atom i) (Fork a b)) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (EABase i a' b')
      | _, _ => None
      end
  | Fork (Atom 14) p =>
      match dec_formula p with
      | Some p' => Some (EAInd p')
      | _ => None
      end
  | Fork (Atom 15) (Fork a b) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (HExt a' b')
      | _, _ => None
      end
  | Fork (Atom 16) (Fork a p) =>
      match dec_term a, dec_formula p with
      | Some a', Some p' => Some (HSep a' p')
      | _, _ => None
      end
  | Fork (Atom 17) (Fork a b) =>
      match dec_term a, dec_term b with
      | Some a', Some b' => Some (HV a' b')
      | _, _ => None
      end
  | Fork (Atom 18) (Atom n) =>
      Some (HNumeral n)
  | _ => None
  end.

Definition enc_justification (x : justification axiom_tag) : code_tree :=
  match x with
  | Ax a => Fork (Atom 0) (enc_axiom a)
  | MP i j => Fork (Atom 1) (Fork (Atom i) (Atom j))
  | Gen i => Fork (Atom 2) (Atom i)
  end.

Definition dec_justification (t : code_tree) : option (justification axiom_tag) :=
  match t with
  | Fork (Atom 0) a =>
      match dec_axiom a with
      | Some a' => Some (Ax a')
      | _ => None
      end
  | Fork (Atom 1) (Fork (Atom i) (Atom j)) =>
      Some (MP i j)
  | Fork (Atom 2) (Atom i) =>
      Some (Gen i)
  | _ => None
  end.

Definition enc_line (l : line axiom_tag) : code_tree :=
  Fork (enc_formula (claim l)) (enc_justification (reason l)).
Definition dec_line (t : code_tree) : option (line axiom_tag) :=
  match t with
  | Fork p r => match dec_formula p, dec_justification r with
               | Some p', Some r' => Some (Line p' r')
               | _, _ => None
               end
  | _ => None
  end.
Fixpoint enc_proof (d : proof_data axiom_tag) : code_tree :=
  match d with [] => Atom 0 | l :: rest => Fork (enc_line l) (enc_proof rest) end.
Fixpoint dec_proof (t : code_tree) : option (proof_data axiom_tag) :=
  match t with
  | Atom 0 => Some []
  | Fork l rest => match dec_line l, dec_proof rest with
                   | Some l', Some rest' => Some (l' :: rest')
                   | _, _ => None
                   end
  | _ => None
  end.

Theorem term_decode_encode t : dec_term (enc_term t) = Some t.
Proof. induction t; cbn; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.
Theorem formula_decode_encode p : dec_formula (enc_formula p) = Some p.
Proof.
  induction p; cbn; now rewrite ?term_decode_encode, ?IHp, ?IHp1, ?IHp2.
Qed.
Theorem theory_decode_encode T : dec_theory (enc_theory T) = Some T.
Proof. destruct T; reflexivity. Qed.
Theorem axiom_decode_encode a : dec_axiom (enc_axiom a) = Some a.
Proof. destruct a; cbn; now rewrite ?term_decode_encode, ?formula_decode_encode. Qed.
Theorem justification_decode_encode r : dec_justification (enc_justification r) = Some r.
Proof. destruct r; cbn; now rewrite ?axiom_decode_encode. Qed.
Theorem line_decode_encode l : dec_line (enc_line l) = Some l.
Proof. destruct l; cbn; now rewrite formula_decode_encode, justification_decode_encode. Qed.
Theorem proof_decode_encode d : dec_proof (enc_proof d) = Some d.
Proof.
  induction d as [|[p r] d IHd]; cbn;
    now rewrite ?formula_decode_encode, ?justification_decode_encode, ?IHd.
Qed.

(* Stable packet-layer aliases. *)
Definition dec_term_encode := term_decode_encode.
Definition dec_formula_encode := formula_decode_encode.
Definition dec_theory_encode := theory_decode_encode.
Definition dec_axiom_encode := axiom_decode_encode.
Definition dec_justification_encode := justification_decode_encode.
Definition dec_line_encode := line_decode_encode.
Definition dec_proof_encode := proof_decode_encode.

Theorem enc_term_injective t u : enc_term t = enc_term u -> t = u.
Proof. intro H; apply (f_equal dec_term) in H; rewrite !term_decode_encode in H; congruence. Qed.
Theorem enc_formula_injective p q : enc_formula p = enc_formula q -> p = q.
Proof. intro H; apply (f_equal dec_formula) in H; rewrite !formula_decode_encode in H; congruence. Qed.
Theorem enc_theory_injective T U : enc_theory T = enc_theory U -> T = U.
Proof. intro H; apply (f_equal dec_theory) in H; rewrite !theory_decode_encode in H; congruence. Qed.
Theorem enc_axiom_injective a b : enc_axiom a = enc_axiom b -> a = b.
Proof. intro H; apply (f_equal dec_axiom) in H; rewrite !axiom_decode_encode in H; congruence. Qed.
Theorem enc_justification_injective r s : enc_justification r = enc_justification s -> r = s.
Proof. intro H; apply (f_equal dec_justification) in H; rewrite !justification_decode_encode in H; congruence. Qed.
Theorem enc_line_injective l m : enc_line l = enc_line m -> l = m.
Proof. intro H; apply (f_equal dec_line) in H; rewrite !line_decode_encode in H; congruence. Qed.
Theorem enc_proof_injective d e : enc_proof d = enc_proof e -> d = e.
Proof. intro H; apply (f_equal dec_proof) in H; rewrite !proof_decode_encode in H; congruence. Qed.

Fixpoint term_size (t : term) : nat :=
  match t with
  | Var _ | Fn0 _ => 1
  | Fn1 _ a => S (term_size a)
  | Fn2 _ a b => S (term_size a + term_size b)
  end.
Fixpoint formula_size (p : formula) : nat :=
  match p with
  | Eq a b | Rel2 _ a b => S (term_size a + term_size b)
  | Rel1 _ a => S (term_size a)
  | Rel3 _ a b c => S (term_size a + term_size b + term_size c)
  | Imp p q => S (formula_size p + formula_size q)
  | Not p | All p => S (formula_size p)
  end.

Lemma term_size_positive t : 0 < term_size t.
Proof. destruct t; cbn; lia. Qed.
Lemma formula_size_positive p : 0 < formula_size p.
Proof. destruct p; cbn; lia. Qed.
Theorem enc_term_size t : term_size t <= tree_nodes (enc_term t).
Proof. induction t; cbn; lia. Qed.
Theorem enc_formula_size p : formula_size p <= tree_nodes (enc_formula p).
Proof.
  induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp]; cbn;
    try pose proof (enc_term_size a);
    try pose proof (enc_term_size b);
    try pose proof (enc_term_size c); lia.
Qed.
Definition formula_size_enc := enc_formula_size.
Definition term_size_enc := enc_term_size.
Theorem term_size_ren rho t : term_size (ren_term rho t) = term_size t.
Proof. induction t; cbn; now rewrite ?IHt, ?IHt1, ?IHt2. Qed.
Theorem formula_size_ren rho p : formula_size (ren rho p) = formula_size p.
Proof.
  revert rho; induction p; intro rho; cbn;
    now rewrite ?term_size_ren, ?IHp, ?IHp1, ?IHp2.
Qed.

(* Explicit syntactic growth bounds. These are bounds on output syntax;
   they do not assert a running-time bound or an EA representability result. *)
Lemma up_subst_size_bound sigma B :
  1 <= B -> (forall x, term_size (sigma x) <= B) ->
  forall x, term_size (up_subst sigma x) <= B.
Proof.
  intros HB Hsigma [|x]; cbn; [exact HB|].
  rewrite term_size_ren; apply Hsigma.
Qed.
Theorem term_size_subst sigma t B :
  1 <= B -> (forall x, term_size (sigma x) <= B) ->
  term_size (subst_term sigma t) <= term_size t * B.
Proof.
  revert sigma; induction t as [x|f|f a IHa|f a IHa b IHb];
    intros sigma HB Hsigma; cbn.
  - specialize (Hsigma x); lia.
  - lia.
  - specialize (IHa sigma HB Hsigma); nia.
  - specialize (IHa sigma HB Hsigma); specialize (IHb sigma HB Hsigma); nia.
Qed.
Theorem formula_size_subst sigma p B :
  1 <= B -> (forall x, term_size (sigma x) <= B) ->
  formula_size (subst sigma p) <= formula_size p * B.
Proof.
  revert sigma; induction p as [a b|r a|r a b|r a b c|p IHp q IHq|p IHp|p IHp];
    intros sigma HB Hsigma; cbn.
  - pose proof (term_size_subst sigma a HB Hsigma).
    pose proof (term_size_subst sigma b HB Hsigma); nia.
  - pose proof (term_size_subst sigma a HB Hsigma); nia.
  - pose proof (term_size_subst sigma a HB Hsigma).
    pose proof (term_size_subst sigma b HB Hsigma); nia.
  - pose proof (term_size_subst sigma a HB Hsigma).
    pose proof (term_size_subst sigma b HB Hsigma).
    pose proof (term_size_subst sigma c HB Hsigma); nia.
  - specialize (IHp sigma HB Hsigma); specialize (IHq sigma HB Hsigma); nia.
  - specialize (IHp sigma HB Hsigma); nia.
  - specialize (IHp (up_subst sigma) HB (up_subst_size_bound sigma HB Hsigma)); nia.
Qed.
Theorem formula_size_subst0 t p :
  formula_size (subst0 t p) <= formula_size p * term_size t.
Proof.
  unfold subst0; apply formula_size_subst.
  - pose proof (term_size_positive t); lia.
  - intros [|x]; cbn; [lia|]. pose proof (term_size_positive t); lia.
Qed.
Theorem induction_formula_size p :
  formula_size (induction_formula p) <= 7 + 5 * formula_size p.
Proof.
  pose proof (formula_size_subst0 zero p) as Hzero.
  assert (Hsucc : formula_size (subst succ_subst p) <= formula_size p * 2).
  { apply formula_size_subst; [lia|]. intros [|x]; cbn [succ_subst succ term_size]; lia. }
  cbn [induction_formula formula_size And term_size zero] in *; nia.
Qed.

Theorem extensionality_formula_size a b :
  formula_size (extensionality_formula a b) = 35 + 6 * term_size a + 6 * term_size b.
Proof.
  cbn [extensionality_formula Iff And mem formula_size term_size].
  rewrite !term_size_ren; lia.
Qed.
Theorem separation_formula_size a p :
  formula_size (separation_formula a p) = 25 + 2 * term_size a + 2 * formula_size p.
Proof.
  cbn [separation_formula Ex Iff And mem formula_size term_size].
  rewrite !term_size_ren, !formula_size_ren; lia.
Qed.
Theorem hierarchy_formula_size a b :
  formula_size (hierarchy_formula a b) = 41 + 4 * term_size a + 4 * term_size b.
Proof.
  cbn [hierarchy_formula subset Ex Iff And mem vh formula_size term_size].
  rewrite !term_size_ren; cbn [term_size vh]; lia.
Qed.

Lemma formula_size_Ex p : formula_size (Ex p) = 3 + formula_size p.
Proof. reflexivity. Qed.
Lemma formula_size_And p q : formula_size (And p q) = 3 + formula_size p + formula_size q.
Proof. cbn; lia. Qed.
Theorem numeral_formula_size n : formula_size (numeral n) = 5 + 34 * n.
Proof.
  induction n; cbn [numeral empty successor Ex And Iff Or formula_size term_size ren_term mem];
    try lia.
Qed.
Theorem numeral_sentence_size n : formula_size (Ex (numeral n)) = 8 + 34 * n.
Proof. rewrite formula_size_Ex, numeral_formula_size; lia. Qed.

Theorem line_claim_size l : formula_size (claim l) <= tree_nodes (enc_line l).
Proof. destruct l as [p r]; cbn; pose proof (enc_formula_size p); lia. Qed.
Theorem proof_claim_size d l : In l d -> formula_size (claim l) <= tree_nodes (enc_proof d).
Proof.
  induction d as [|a d IH]; cbn; intro H; [contradiction|].
  destruct H as [E|H].
  - subst; pose proof (line_claim_size l) as Hsize; cbn in Hsize; lia.
  - specialize (IH H); lia.
Qed.
Theorem proof_length_bound d : length d <= tree_nodes (enc_proof d).
Proof. induction d; cbn; lia. Qed.

Theorem axiom_numeral_size T n p : axiom_formula T (HNumeral n) = Some p ->
  formula_size p = 8 + 34 * n.
Proof. intro H; apply numeral_guard in H as [_ H]; subst p; apply numeral_sentence_size. Qed.
Theorem checked_line_numeral_size T previous p n :
  check_line (axiom_formula T) previous (Line p (Ax (HNumeral n))) = true ->
  formula_size p = 8 + 34 * n.
Proof.
  cbn. destruct (axiom_formula T (HNumeral n)) as [q|] eqn:E; try discriminate.
  intro H; apply formula_eqb_eq in H; subst p; now apply axiom_numeral_size in E.
Qed.
Theorem checked_lines_numeral_size T previous d p n :
  check_lines (axiom_formula T) previous d = true ->
  In (Line p (Ax (HNumeral n))) d -> formula_size p = 8 + 34 * n.
Proof.
  revert previous; induction d as [|l d IH]; intros previous H Hin; cbn in *; [contradiction|].
  apply andb_true_iff in H as [Hl Hd]. destruct Hin as [E|Hin].
  - subst l; now apply checked_line_numeral_size in Hl.
  - eapply IH; eassumption.
Qed.
Theorem accepted_numeral_size T d target p n :
  check_proof T d target = true -> In (Line p (Ax (HNumeral n))) d ->
  formula_size p = 8 + 34 * n.
Proof.
  intros H Hin. eapply checked_lines_numeral_size; [|exact Hin].
  exact (check_valid (axiom_formula T) d target H).
Qed.
Theorem accepted_numeral_index_bound T d target p n :
  check_proof T d target = true -> In (Line p (Ax (HNumeral n))) d ->
  n <= tree_nodes (enc_proof d).
Proof.
  intros H Hin. pose proof (accepted_numeral_size T d target p n H Hin) as Hsize.
  pose proof (proof_claim_size d (Line p (Ax (HNumeral n))) Hin) as Hclaim.
  cbn in Hclaim; lia.
Qed.


(* Numeric payload weight deliberately counts a natural field n by n, not
   by its binary bit length. In particular HNumeral n has weight 1+n.
   The output-size result below is an explicit elementary syntactic bound,
   with the compressed index accounted for; it is not a runtime theorem. *)
Definition axiom_payload_size (a : axiom_tag) : nat :=
  match a with
  | LK p q | LC p q | LAllDist p q => 1 + formula_size p + formula_size q
  | LS p q r => 1 + formula_size p + formula_size q + formula_size r
  | LVacuous p | EAInd p => 1 + formula_size p
  | LInstantiate p t => 1 + formula_size p + term_size t
  | LEqRefl a => 1 + term_size a
  | LEqEuclid a b c => 1 + term_size a + term_size b + term_size c
  | LFn1 f a b | LRel1 f a b => 1 + f + term_size a + term_size b
  | LFn2 f a b c d | LRel2 f a b c d =>
      1 + f + term_size a + term_size b + term_size c + term_size d
  | LRel3 r a b c d e f =>
      1 + r + term_size a + term_size b + term_size c + term_size d + term_size e + term_size f
  | EABase i a b => 1 + i + term_size a + term_size b
  | HExt a b | HV a b => 1 + term_size a + term_size b
  | HSep a p => 1 + term_size a + formula_size p
  | HNumeral n => 1 + n
  end.

Lemma ea_base_output_size i a b p : ea_base_formula i a b = Some p ->
  formula_size p <= 32 * (1 + term_size a + term_size b).
Proof.
  intro H.
  do 11 (destruct i as [|i];
    [cbn in H; try discriminate; inversion H; subst p; clear H;
     cbn [formula_size term_size And Or Iff le add mul succ exp2 zero one]; nia|]).
  discriminate.
Qed.

Theorem raw_axiom_output_size T a p : raw_axiom T a = Some p ->
  formula_size p <= 100 * axiom_payload_size a * axiom_payload_size a.
Proof.
  destruct a as [p0 q|p0 q r|p0 q|p0 q|p0|p0 t|a|a b c|f a b|f a b c d|
                 r a b|r a b c d|r a b c d e f|i a b|p0|a b|a p0|a b|n];
    cbn [raw_axiom]; intro H.
  - inversion H; subst p; cbn [formula_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size].
    rewrite formula_size_ren; nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size].
    pose proof (formula_size_subst0 t p0); nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size term_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size term_size axiom_payload_size]; nia.
  - inversion H; subst p; cbn [formula_size term_size axiom_payload_size Iff And]; nia.
  - inversion H; subst p; cbn [formula_size term_size axiom_payload_size Iff And]; nia.
  - inversion H; subst p; cbn [formula_size term_size axiom_payload_size Iff And]; nia.
  - destruct (is_ea T); try discriminate.
    apply ea_base_output_size in H; cbn [axiom_payload_size]; nia.
  - apply guard_some in H as [_ H]; subst p.
    pose proof (induction_formula_size p0); cbn [axiom_payload_size]; nia.
  - apply guard_some in H as [_ H]; subst p.
    rewrite extensionality_formula_size; cbn [axiom_payload_size]; nia.
  - apply guard_some in H as [_ H]; subst p.
    rewrite separation_formula_size; cbn [axiom_payload_size]; nia.
  - apply guard_some in H as [_ H]; subst p.
    rewrite hierarchy_formula_size; cbn [axiom_payload_size]; nia.
  - apply guard_some in H as [_ H]; subst p.
    rewrite numeral_sentence_size; cbn [axiom_payload_size]; nia.
Qed.
Theorem accepted_axiom_output_size T a p : axiom_formula T a = Some p ->
  formula_size p <= 100 * axiom_payload_size a * axiom_payload_size a.
Proof.
  unfold axiom_formula.
  destruct (raw_axiom T a) as [q|] eqn:E; [|discriminate].
  intro H; apply guard_some in H as [_ H]; subst q.
  now apply raw_axiom_output_size in E.
Qed.

Print Assumptions term_decode_encode.
Print Assumptions formula_decode_encode.
Print Assumptions axiom_decode_encode.
Print Assumptions proof_decode_encode.
Print Assumptions enc_proof_injective.
Print Assumptions enc_formula_size.
Print Assumptions numeral_formula_size.
Print Assumptions accepted_numeral_index_bound.
Print Assumptions formula_size_subst.
Print Assumptions formula_size_subst0.
Print Assumptions induction_formula_size.
Print Assumptions raw_axiom_output_size.
Print Assumptions accepted_axiom_output_size.
