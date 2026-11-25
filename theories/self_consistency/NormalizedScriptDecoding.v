(** Measured decoding of the literal N/A/W certificate alphabet.
    Failed and successful parses use the same structural work bound. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization ExplicitDecoderExecution.
Module NormalizedScriptDecoding.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  ExplicitDecoderExecution.ExplicitDecoderExecution.

Fixpoint normal_run c : option NCert*nat :=
  match c with
  | Pair (Atom CVar) a=>a <~ atomic_run a ;; ret (NAtomic a)
  | Pair (Atom CAbstraction) (Pair a b)=>
      a <~ normal_run a ;; b <~ normal_run b ;; ret (NLambda a b)
  | Pair (Atom CConversion) (Pair w q)=>
      w <~ weak_run w ;; q <~ normal_run q ;; ret (NExpand w q)
  | _=>fail
  end
with atomic_run c : option ACert*nat :=
  match c with
  | Atom TSort=>ret ASort
  | Atom TVar=>ret AVar
  | Pair (Atom TPi) (Pair a b)=>
      a <~ normal_run a ;; b <~ normal_run b ;; ret (AProduct a b)
  | Pair (Atom TApp) (Pair f u)=>
      f <~ atomic_run f ;; u <~ normal_run u ;; ret (AApplication f u)
  | _=>fail
  end
with weak_run c : option WCert*nat :=
  match c with
  | Pair (Atom SContract) (Pair a u)=>
      a <~ normal_run a ;; u <~ normal_run u ;; ret (WBeta a u)
  | Pair (Atom SAppLeft) w=>w <~ weak_run w ;; ret (WFunction w)
  | _=>fail
  end.

Theorem values : forall c,
  fst (normal_run c)=decodeN c /\ fst (atomic_run c)=decodeA c /\
  fst (weak_run c)=decodeW c.
Proof.
  fix IH 1;intro c;destruct c as [t|a b].
  - destruct t;repeat split;reflexivity.
  - destruct a as [t|a a'];[|repeat split;reflexivity].
    destruct t;try (repeat split;reflexivity).
    all: try solve [repeat split;cbn [normal_run atomic_run weak_run decodeN decodeA decodeW];
      repeat (apply bind_agrees;[apply IH|intro]);reflexivity].
    all: destruct b as [s|x y];try (repeat split;reflexivity).
    all: repeat split;cbn [normal_run atomic_run weak_run decodeN decodeA decodeW];
      repeat (apply bind_agrees;[apply IH|intro]);reflexivity.
Qed.
Theorem work : forall c,
  snd (normal_run c)<=8*code_size c /\ snd (atomic_run c)<=8*code_size c /\
  snd (weak_run c)<=8*code_size c.
Proof.
  fix IH 1;intro c;destruct c as [t|a b].
  - destruct t;cbn [normal_run atomic_run weak_run ret fail snd code_size];repeat split;lia.
  - destruct a as [t|a a'];[|cbn [normal_run atomic_run weak_run fail snd code_size];repeat split;lia].
    destruct t;try solve [cbn [normal_run atomic_run weak_run fail snd code_size];repeat split;lia].
    all: try solve [repeat split;cbn [normal_run atomic_run weak_run];
      first [cbn [fail snd code_size];lia|
        eapply Nat.le_trans;[apply bind_work;[apply IH|intros;cbn [ret snd];reflexivity]|cbn [code_size];lia]]].
    all: destruct b as [s|x y].
    all: repeat split;cbn [normal_run atomic_run weak_run];
      try solve [cbn [fail snd code_size];lia].
    all: eapply Nat.le_trans;[apply bind_work;[apply IH|intros;
      first [apply bind_work;[apply IH|intros;cbn [ret snd];reflexivity]
      |cbn [ret snd];reflexivity]]|cbn [code_size];lia].
Qed.

Theorem exact_codes : forall c,
  (forall d,decodeN c=Some d->encodeN d=c) /\
  (forall d,decodeA c=Some d->encodeA d=c) /\
  (forall d,decodeW c=Some d->encodeW d=c).
Proof.
  fix IH 1;intro c;destruct c as [t|a b].
  - destruct t;repeat split;intros d H;try discriminate;inversion H;reflexivity.
  - destruct a as [t|a a'];[|repeat split;intros;discriminate].
    destruct t;try solve [repeat split;intros;discriminate].
    all: try solve [repeat split;intros d H;cbn [decodeN decodeA decodeW] in H;try discriminate;
      repeat match type of H with
      | context [decodeA ?x]=>let E:=fresh "E" in destruct (decodeA x) eqn:E;
          cbn [bind] in H;try discriminate;pose proof (proj1 (proj2 (IH x)) _ E)
      | context [decodeW ?x]=>let E:=fresh "E" in destruct (decodeW x) eqn:E;
          cbn [bind] in H;try discriminate;pose proof (proj2 (proj2 (IH x)) _ E)
      end;inversion H;subst;cbn [encodeN encodeA encodeW];congruence].
    all: destruct b as [s|x y].
    all: repeat split;intros d H;cbn [decodeN decodeA decodeW] in H;try discriminate.
    all: repeat match type of H with
      | context [decodeN ?x]=>let E:=fresh "E" in destruct (decodeN x) eqn:E;
          cbn [bind] in H;try discriminate;pose proof (proj1 (IH x) _ E)
      | context [decodeA ?x]=>let E:=fresh "E" in destruct (decodeA x) eqn:E;
          cbn [bind] in H;try discriminate;pose proof (proj1 (proj2 (IH x)) _ E)
      | context [decodeW ?x]=>let E:=fresh "E" in destruct (decodeW x) eqn:E;
          cbn [bind] in H;try discriminate;pose proof (proj2 (proj2 (IH x)) _ E)
      end;inversion H;subst;cbn [encodeN encodeA encodeW];congruence.
Qed.
End NormalizedScriptDecoding.
Print Assumptions NormalizedScriptDecoding.values.
Print Assumptions NormalizedScriptDecoding.work.
Print Assumptions NormalizedScriptDecoding.exact_codes.
