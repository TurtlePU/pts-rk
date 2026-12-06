(** A prefix-free binary codec for the existing finite tree alphabet.
    Numerical proof codes have one leading sentinel bit. Tree size and
    numerical bit length are compared on ALL parsed inputs. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia
  NArith.NArith NArith.Nnat PArith.Pnat.
From PTSrk.SelfConsistency Require Import StructuralCodes.
Import ListNotations.

Module ProofBinaryCodec.

Definition tag_bits t : list bool :=
  match t with
  | NZero => [false;false;false;false;false]
  | POne => [true;false;false;false;false]
  | PEven => [false;true;false;false;false]
  | POdd => [true;true;false;false;false]
  | TSort => [false;false;true;false;false]
  | TVar => [true;false;true;false;false]
  | TPi => [false;true;true;false;false]
  | TLam => [true;true;true;false;false]
  | TApp => [false;false;false;true;false]
  | SContract => [true;false;false;true;false]
  | SPiLeft => [false;true;false;true;false]
  | SPiRight => [true;true;false;true;false]
  | SLamLeft => [false;false;true;true;false]
  | SLamRight => [true;false;true;true;false]
  | SAppLeft => [false;true;true;true;false]
  | SAppRight => [true;true;true;true;false]
  | ERefl => [false;false;false;false;true]
  | EReduce => [true;false;false;false;true]
  | ESym => [false;true;false;false;true]
  | ETrans => [true;true;false;false;true]
  | CSort => [false;false;true;false;true]
  | CVar => [true;false;true;false;true]
  | CProduct => [false;true;true;false;true]
  | CAbstraction => [true;true;true;false;true]
  | CApplication => [false;false;false;true;true]
  | CConversion => [true;false;false;true;true]
  | GEmpty => [false;true;false;true;true]
  | GExtend => [true;true;false;true;true]
  | Input => [false;false;true;true;true]
  end.
Definition read_tag a b c d e : option tag :=
  match a,b,c,d,e with
  | false,false,false,false,false => Some NZero
  | true,false,false,false,false => Some POne
  | false,true,false,false,false => Some PEven
  | true,true,false,false,false => Some POdd
  | false,false,true,false,false => Some TSort
  | true,false,true,false,false => Some TVar
  | false,true,true,false,false => Some TPi
  | true,true,true,false,false => Some TLam
  | false,false,false,true,false => Some TApp
  | true,false,false,true,false => Some SContract
  | false,true,false,true,false => Some SPiLeft
  | true,true,false,true,false => Some SPiRight
  | false,false,true,true,false => Some SLamLeft
  | true,false,true,true,false => Some SLamRight
  | false,true,true,true,false => Some SAppLeft
  | true,true,true,true,false => Some SAppRight
  | false,false,false,false,true => Some ERefl
  | true,false,false,false,true => Some EReduce
  | false,true,false,false,true => Some ESym
  | true,true,false,false,true => Some ETrans
  | false,false,true,false,true => Some CSort
  | true,false,true,false,true => Some CVar
  | false,true,true,false,true => Some CProduct
  | true,true,true,false,true => Some CAbstraction
  | false,false,false,true,true => Some CApplication
  | true,false,false,true,true => Some CConversion
  | false,true,false,true,true => Some GEmpty
  | true,true,false,true,true => Some GExtend
  | false,false,true,true,true => Some Input
  | _,_,_,_,_ => None
  end.

Lemma tag_bits_length t : length (tag_bits t) = 5.
Proof. destruct t; reflexivity. Qed.

Fixpoint binary c : list bool :=
  match c with
  | Atom t => false :: tag_bits t
  | Pair a b => true :: (binary a ++ binary b)
  end.
Theorem binary_size c : code_size c <= length (binary c) <= 6 * code_size c.
Proof.
  induction c; cbn [binary code_size length]; [rewrite tag_bits_length | rewrite length_app]; lia.
Qed.

Fixpoint read (fuel : nat) (xs : list bool) : option (code * list bool) :=
  match fuel,xs with
  | S k,false :: a :: b :: c :: d :: e :: xs =>
      t <- read_tag a b c d e ;; Some (Atom t,xs)
  | S k,true :: xs =>
      p <- read k xs ;; q <- read k (snd p) ;; Some (Pair (fst p) (fst q),snd q)
  | _,_ => None
  end.

Theorem read_roundtrip c : forall fuel rest, code_size c <= fuel ->
  read fuel (binary c ++ rest) = Some (c,rest).
Proof.
  induction c as [t|a IHa b IHb]; intros [|fuel] rest HB;
    cbn [code_size] in HB; try lia.
  - destruct t; reflexivity.
  - cbn [binary app read]; rewrite <- app_assoc.
    rewrite IHa by lia; cbn [bind fst snd].
    rewrite IHb by lia; reflexivity.
Qed.

Theorem read_prefix fuel : forall xs c rest,
  read fuel xs = Some (c,rest) -> xs = binary c ++ rest.
Proof.
  induction fuel; intros xs c rest H; [discriminate |].
  destruct xs as [|h xs]; [discriminate|]; destruct h.
  - cbn [read] in H.
    destruct (read fuel xs) as [[a tail]|] eqn:EA; cbn [bind fst snd] in H; [|discriminate].
    destruct (read fuel tail) as [[b ending]|] eqn:EB; cbn [bind fst snd] in H; [|discriminate].
    inversion H; subst c ending; cbn [binary app].
    rewrite (IHfuel _ _ _ EA), (IHfuel _ _ _ EB), app_assoc; reflexivity.
  - destruct xs as [|a xs]; [discriminate|].
    destruct xs as [|b xs]; [discriminate|].
    destruct xs as [|d xs]; [discriminate|].
    destruct xs as [|e xs]; [discriminate|].
    destruct xs as [|f xs]; [discriminate|].
    destruct a,b,d,e,f; cbn [read read_tag bind] in H;
      try discriminate; inversion H; reflexivity.
Qed.

Definition decode_bits xs : option code :=
  match read (length xs) xs with Some (c,[]) => Some c | _ => None end.
Theorem binary_roundtrip c : decode_bits (binary c) = Some c.
Proof.
  unfold decode_bits.
  pose proof (read_roundtrip c (length (binary c)) [] (proj1 (binary_size c))) as H.
  rewrite app_nil_r in H; rewrite H; reflexivity.
Qed.
Theorem binary_decode_exact xs c : decode_bits xs = Some c -> binary c = xs.
Proof.
  unfold decode_bits; destruct (read (length xs) xs) as [[d tail]|] eqn:E; [|discriminate].
  destruct tail; [|discriminate]; intro H; inversion H; subst d.
  apply read_prefix in E; rewrite app_nil_r in E; symmetry; exact E.
Qed.

Fixpoint pack (xs : list bool) : positive :=
  match xs with [] => xH | b :: xs => if b then xI (pack xs) else xO (pack xs) end.
Fixpoint unpack p : list bool :=
  match p with xH => [] | xO p => false :: unpack p | xI p => true :: unpack p end.
Fixpoint positive_length p : nat :=
  match p with xH => 1 | xO p | xI p => S (positive_length p) end.

Lemma unpack_pack xs : unpack (pack xs) = xs.
Proof. induction xs as [|b xs IH]; [reflexivity|]; destruct b; cbn; now rewrite IH. Qed.
Lemma pack_unpack p : pack (unpack p) = p.
Proof. induction p; cbn; try rewrite IHp; reflexivity. Qed.
Lemma pack_length xs : positive_length (pack xs) = S (length xs).
Proof. induction xs as [|b xs IH]; [reflexivity|]; destruct b; cbn; now rewrite IH. Qed.

Definition encode c := N.to_nat (Npos (pack (binary c))).
Definition decode p : option code :=
  match N.of_nat p with N0 => None | Npos q => decode_bits (unpack q) end.
Definition bitlength p :=
  match N.of_nat p with N0 => 0 | Npos q => positive_length q end.

Theorem roundtrip c : decode (encode c) = Some c.
Proof.
  unfold decode,encode; rewrite N2Nat.id; rewrite unpack_pack; apply binary_roundtrip.
Qed.
Theorem decode_exact p c : decode p = Some c -> encode c = p.
Proof.
  unfold decode; destruct (N.of_nat p) as [|q] eqn:E; [discriminate|].
  intro H; apply binary_decode_exact in H.
  unfold encode; rewrite H, pack_unpack.
  pose proof (Nat2N.id p) as HP; rewrite E in HP; exact HP.
Qed.
Theorem encode_injective c d : encode c = encode d -> c = d.
Proof.
  intro H; pose proof (roundtrip c) as E; rewrite H, roundtrip in E; congruence.
Qed.
Theorem encoded_bitlength c : bitlength (encode c) = S (length (binary c)).
Proof. unfold bitlength,encode; rewrite N2Nat.id; apply pack_length. Qed.

Theorem encoded_size c :
  S (code_size c) <= bitlength (encode c) <= S (6 * code_size c).
Proof. rewrite encoded_bitlength; pose proof (binary_size c); lia. Qed.
Theorem decoded_size p c : decode p = Some c ->
  S (code_size c) <= bitlength p <= S (6 * code_size c).
Proof. intro H; apply decode_exact in H; rewrite <- H; apply encoded_size. Qed.

Lemma positive_lower p : 2 ^ (positive_length p - 1) <= Pos.to_nat p.
Proof.
  induction p; cbn [positive_length].
  - rewrite Pos2Nat.inj_xI.
    assert (HP : 1 <= positive_length p) by (destruct p; cbn; lia).
    replace (S (positive_length p) - 1) with (S (positive_length p - 1)) by lia.
    cbn [Nat.pow]; lia.
  - rewrite Pos2Nat.inj_xO.
    assert (HP : 1 <= positive_length p) by (destruct p; cbn; lia).
    replace (S (positive_length p) - 1) with (S (positive_length p - 1)) by lia.
    cbn [Nat.pow]; lia.
  - reflexivity.
Qed.
Theorem bitlength_lower p : p <> 0 -> 2 ^ (bitlength p - 1) <= p.
Proof.
  unfold bitlength; pose proof (Nat2N.id p) as HP.
  destruct (N.of_nat p) as [|q]; cbn [N.to_nat] in HP.
  - subst p; contradiction.
  - intro H; rewrite <- HP; apply positive_lower.
Qed.
Theorem encoded_lower c : 2 ^ (bitlength (encode c) - 1) <= encode c.
Proof.
  apply bitlength_lower; intro H; pose proof (roundtrip c) as E.
  rewrite H in E; discriminate.
Qed.
Theorem zero_rejected : decode 0 = None.
Proof. reflexivity. Qed.

End ProofBinaryCodec.
Print Assumptions ProofBinaryCodec.binary_size.
Print Assumptions ProofBinaryCodec.read_prefix.
Print Assumptions ProofBinaryCodec.roundtrip.
Print Assumptions ProofBinaryCodec.decode_exact.
Print Assumptions ProofBinaryCodec.decoded_size.
Print Assumptions ProofBinaryCodec.encoded_lower.
