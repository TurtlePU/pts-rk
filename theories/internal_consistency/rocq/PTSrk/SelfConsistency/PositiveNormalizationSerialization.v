(** Literal finite-alphabet representation of the positive certificate
    candidate. The Boolean relation checks a supplied finite tree; it does not
    decide normalization of a bare term. Scope parsing precedes checking.
    This is external code, not yet a native PTS program or the final arithmetic
    proof predicate. *)
From Stdlib Require Import Bool.Bool.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import SN.
From Interpretation_of_R Require Import DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes
  PositiveNormalizationCertificates PositiveNormalizationEvaluation.

Module PositiveNormalizationSerialization.
Import PositiveNormalizationCertificates.PositiveNormalizationCertificates.

Fixpoint encodeN (d:NCert) : code :=
  match d with
  | NAtomic a=>Pair(Atom CVar)(encodeA a)
  | NLambda a b=>Pair(Atom CAbstraction)(Pair(encodeN a)(encodeN b))
  | NExpand w q=>Pair(Atom CConversion)(Pair(encodeW w)(encodeN q))
  end
with encodeA (a:ACert) : code :=
  match a with
  | ASort=>Atom TSort
  | AVar=>Atom TVar
  | AProduct a b=>Pair(Atom TPi)(Pair(encodeN a)(encodeN b))
  | AApplication f u=>Pair(Atom TApp)(Pair(encodeA f)(encodeN u))
  end
with encodeW (w:WCert) : code :=
  match w with
  | WBeta a u=>Pair(Atom SContract)(Pair(encodeN a)(encodeN u))
  | WFunction w=>Pair(Atom SAppLeft)(encodeW w)
  end.

Fixpoint decodeN (c:code) : option NCert :=
  match c with
  | Pair(Atom CVar)a=>a<-decodeA a;;Some(NAtomic a)
  | Pair(Atom CAbstraction)(Pair a b)=>
      a<-decodeN a;;b<-decodeN b;;Some(NLambda a b)
  | Pair(Atom CConversion)(Pair w q)=>
      w<-decodeW w;;q<-decodeN q;;Some(NExpand w q)
  | _=>None
  end
with decodeA (c:code) : option ACert :=
  match c with
  | Atom TSort=>Some ASort
  | Atom TVar=>Some AVar
  | Pair(Atom TPi)(Pair a b)=>a<-decodeN a;;b<-decodeN b;;Some(AProduct a b)
  | Pair(Atom TApp)(Pair f u)=>f<-decodeA f;;u<-decodeN u;;Some(AApplication f u)
  | _=>None
  end
with decodeW (c:code) : option WCert :=
  match c with
  | Pair(Atom SContract)(Pair a u)=>a<-decodeN a;;u<-decodeN u;;Some(WBeta a u)
  | Pair(Atom SAppLeft)w=>w<-decodeW w;;Some(WFunction w)
  | _=>None
  end.

Theorem certificate_roundtrips :
  (forall d,decodeN(encodeN d)=Some d) /\
  (forall a,decodeA(encodeA a)=Some a) /\
  (forall w,decodeW(encodeW w)=Some w).
Proof.
  apply certificates_induction;intros;
    cbn[encodeN encodeA encodeW decodeN decodeA decodeW];
    repeat first[match goal with H:_=Some _|-_=>rewrite H end|progress cbn[bind]];
    reflexivity.
Qed.
Lemma ncert_roundtrip d : decodeN(encodeN d)=Some d.
Proof. apply certificate_roundtrips. Qed.
Lemma acert_roundtrip a : decodeA(encodeA a)=Some a.
Proof. apply certificate_roundtrips. Qed.
Lemma wcert_roundtrip w : decodeW(encodeW w)=Some w.
Proof. apply certificate_roundtrips. Qed.
Theorem ncert_encoding_injective p q : encodeN p=encodeN q -> p=q.
Proof.
  intro H;pose proof(ncert_roundtrip p)as E.
  rewrite H,ncert_roundtrip in E;now injection E.
Qed.

(** An explicit candidate for the lower Boolean certificate relation.
    Both arguments are raw finite codes; malformed/scope-invalid inputs fail. *)
Definition valid (n:nat)(t d:code) : bool :=
  match decode_term t n,decodeN d with
  | Some t,Some d=>checkN t d
  | _,_=>false
  end.
Theorem valid_encoding n(t:Term nat n)d :
  valid n(encode_term t)(encodeN d)=checkN t d.
Proof. unfold valid;now rewrite term_roundtrip,ncert_roundtrip. Qed.

Theorem valid_sound n t d : valid n t d=true ->
  exists M c, decode_term t n=Some M /\ decodeN d=Some c /\ SN.SN M.
Proof.
  unfold valid;destruct(decode_term t n)as[M|]eqn:HT;
    destruct(decodeN d)as[c|]eqn:HC;try discriminate.
  intro H;exists M,c;repeat split;try reflexivity.
  exact(checkN_sound c n M H).
Qed.

Definition evaluate_raw (n:nat)(t d:code) : option code :=
  t<-decode_term t n;;d<-decodeN d;;
  option_map encode_term
    (PositiveNormalizationEvaluation.PositiveNormalizationEvaluation.evaluate t d).

Theorem valid_evaluation n t d : valid n t d=true ->
  exists M c u,
    decode_term t n=Some M /\ decodeN d=Some c /\
    evaluate_raw n t d=Some(encode_term u) /\
    RkEval.whnf
      (PositiveNormalizationEvaluation.PositiveNormalizationEvaluation.head_budget c)M=
      RkEval.Finished u.
Proof.
  unfold valid,evaluate_raw;destruct(decode_term t n)as[M|]eqn:HT;
    destruct(decodeN d)as[c|]eqn:HC;try discriminate.
  intro H;destruct
    (PositiveNormalizationEvaluation.PositiveNormalizationEvaluation.evaluate_accepted c n M H)
    as[u[HE HN]].
  exists M,c,u;repeat split;try reflexivity.
  - cbn[bind];now rewrite HE.
  - exact HN.
Qed.

End PositiveNormalizationSerialization.
Print Assumptions PositiveNormalizationSerialization.certificate_roundtrips.
Print Assumptions PositiveNormalizationSerialization.ncert_encoding_injective.
Print Assumptions PositiveNormalizationSerialization.valid_sound.
Print Assumptions PositiveNormalizationSerialization.valid_evaluation.
