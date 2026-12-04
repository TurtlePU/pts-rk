(** Serialization of all auxiliary/readback rule fields and a finite
    candidate universe. Completeness is relative to the stated field-code
    budget; no original-source bound is assumed for that budget. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat NArith.NArith NArith.Nnat PArith.Pnat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization ProofBinaryCodec
  NormalizedHornRules NormalizedHornCoverage FiniteHornClosure FiniteHornExecution FiniteHornTables.
Module NormalizedHornUniverse.
Import ContextLookupCodes.ContextLookupCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  NormalizedHornRules.NormalizedHornRules NormalizedHornCoverage.NormalizedHornCoverage.
Import ListNotations.
Definition encode_instance r : code:=let '(k,xs):=match r with
| HEmpty=>(0,[])
| @HExtend n G A a=>(1,[encode_nat n;encode_ctx G;encode_term A;encode_nat a])
| @HSort n G i=>(2,[encode_nat n;encode_ctx G;encode_nat i])
| @HVariable n G i=>(3,[encode_nat n;encode_ctx G;encode_nat (fin_number i)])
| @HProduct n G Ann B A da a b=>(4,[encode_nat n;encode_ctx G;encode_term Ann;encode_term B;encode_term A;encodeN da;encode_nat a;encode_nat b])
| @HLambda n G Ann t A B da a b=>(5,[encode_nat n;encode_ctx G;encode_term Ann;encode_term t;encode_term A;encode_term B;encodeN da;encode_nat a;encode_nat b])
| @HApplication n G f u A B C du U a b dc=>(6,[encode_nat n;encode_ctx G;encode_term f;encode_term u;encode_term A;encode_term B;encode_term C;encodeN du;encode_term U;encode_nat a;encode_nat b;encodeN dc])
| @NormalAtomic n t d v=>(7,[encode_nat n;encode_term t;encodeA d;encode_term v])
| @NormalLambda n A b A' b' da db=>(8,[encode_nat n;encode_term A;encode_term b;encode_term A';encode_term b';encodeN da;encodeN db])
| @NormalExpand n t w q u v=>(9,[encode_nat n;encode_term t;encodeW w;encodeN q;encode_term u;encode_term v])
| @AtomicSort n i=>(10,[encode_nat n;encode_nat i])
| @AtomicVariable n i=>(11,[encode_nat n;encode_nat (fin_number i)])
| @AtomicProduct n A B A' B' da db=>(12,[encode_nat n;encode_term A;encode_term B;encode_term A';encode_term B';encodeN da;encodeN db])
| @AtomicApplication n f u f' u' df du=>(13,[encode_nat n;encode_term f;encode_term u;encode_term f';encode_term u';encodeA df;encodeN du])
end in Pair (encode_nat k) (ExplicitRuleCodes.encode_list xs).

Definition decode_fields k xs : option instance:=match k,xs with
| 0,[]=>Some (HEmpty)
| 1,[n;G;A;a]=>n<-decode_nat n;;G<-decode_ctx G n;;A<-decode_term A n;;a<-decode_nat a;;Some (@HExtend n G A a)
| 2,[n;G;i]=>n<-decode_nat n;;G<-decode_ctx G n;;i<-decode_nat i;;Some (@HSort n G i)
| 3,[n;G;i]=>n<-decode_nat n;;G<-decode_ctx G n;;i<-decode_nat i;;i<-decode_fin n i;;Some (@HVariable n G i)
| 4,[n;G;Ann;B;A;da;a;b]=>n<-decode_nat n;;G<-decode_ctx G n;;Ann<-decode_term Ann n;;B<-decode_term B (S n);;A<-decode_term A n;;da<-decodeN da;;a<-decode_nat a;;b<-decode_nat b;;Some (@HProduct n G Ann B A da a b)
| 5,[n;G;Ann;t;A;B;da;a;b]=>n<-decode_nat n;;G<-decode_ctx G n;;Ann<-decode_term Ann n;;t<-decode_term t (S n);;A<-decode_term A n;;B<-decode_term B (S n);;da<-decodeN da;;a<-decode_nat a;;b<-decode_nat b;;Some (@HLambda n G Ann t A B da a b)
| 6,[n;G;f;u;A;B;C;du;U;a;b;dc]=>n<-decode_nat n;;G<-decode_ctx G n;;f<-decode_term f n;;u<-decode_term u n;;A<-decode_term A n;;B<-decode_term B (S n);;C<-decode_term C n;;du<-decodeN du;;U<-decode_term U n;;a<-decode_nat a;;b<-decode_nat b;;dc<-decodeN dc;;Some (@HApplication n G f u A B C du U a b dc)
| 7,[n;t;d;v]=>n<-decode_nat n;;t<-decode_term t n;;d<-decodeA d;;v<-decode_term v n;;Some (@NormalAtomic n t d v)
| 8,[n;A;b;A';b';da;db]=>n<-decode_nat n;;A<-decode_term A n;;b<-decode_term b (S n);;A'<-decode_term A' n;;b'<-decode_term b' (S n);;da<-decodeN da;;db<-decodeN db;;Some (@NormalLambda n A b A' b' da db)
| 9,[n;t;w;q;u;v]=>n<-decode_nat n;;t<-decode_term t n;;w<-decodeW w;;q<-decodeN q;;u<-decode_term u n;;v<-decode_term v n;;Some (@NormalExpand n t w q u v)
| 10,[n;i]=>n<-decode_nat n;;i<-decode_nat i;;Some (@AtomicSort n i)
| 11,[n;i]=>n<-decode_nat n;;i<-decode_nat i;;i<-decode_fin n i;;Some (@AtomicVariable n i)
| 12,[n;A;B;A';B';da;db]=>n<-decode_nat n;;A<-decode_term A n;;B<-decode_term B (S n);;A'<-decode_term A' n;;B'<-decode_term B' (S n);;da<-decodeN da;;db<-decodeN db;;Some (@AtomicProduct n A B A' B' da db)
| 13,[n;f;u;f';u';df;du]=>n<-decode_nat n;;f<-decode_term f n;;u<-decode_term u n;;f'<-decode_term f' n;;u'<-decode_term u' n;;df<-decodeA df;;du<-decodeN du;;Some (@AtomicApplication n f u f' u' df du)
| _,_=>None end.
Definition decode_instance c:=match c with
| Pair k xs=>k<-decode_nat k;;xs<-ExplicitRuleCodes.decode_list xs;;decode_fields k xs
| _=>None end.
Theorem instance_roundtrip i : decode_instance (encode_instance i)=Some i.
Proof.
  destruct i;cbn [encode_instance decode_instance];rewrite nat_roundtrip;cbn [bind];
    rewrite ExplicitRuleCodes.list_roundtrip;cbn [bind decode_fields];
    repeat first [rewrite nat_roundtrip|rewrite ctx_roundtrip|rewrite term_roundtrip|
      rewrite fin_roundtrip|rewrite ncert_roundtrip|rewrite acert_roundtrip|rewrite wcert_roundtrip|
      progress cbn [bind]];reflexivity.
Qed.

Lemma positive_upper p : Pos.to_nat p<2^(ProofBinaryCodec.positive_length p).
Proof.
  induction p;cbn [ProofBinaryCodec.positive_length Nat.pow];
    rewrite ?Pos2Nat.inj_xI,?Pos2Nat.inj_xO;lia.
Qed.
Lemma binary_upper c : ProofBinaryCodec.encode c<2^(6*code_size c+1).
Proof.
  pose proof (positive_upper (ProofBinaryCodec.pack (ProofBinaryCodec.binary c))) as HP.
  rewrite ProofBinaryCodec.pack_length in HP;pose proof (proj2 (ProofBinaryCodec.binary_size c)) as HB.
  change (ProofBinaryCodec.encode c<2^S (length (ProofBinaryCodec.binary c))) in HP.
  eapply Nat.lt_le_trans;[exact HP|apply Nat.pow_le_mono_r;lia].
Qed.
Definition code_limit F:=2^(6*F+1).
Definition decode_number p:=c<-ProofBinaryCodec.decode p;;decode_instance c.
Definition candidates_at F p:=match decode_number p with
| Some i=>if Nat.leb (code_size (encode_instance i)) F then [i] else []
| None=>[] end.
Definition universe F:=flat_map (candidates_at F) (seq 0 (code_limit F)).
Lemma numbered_roundtrip i : decode_number (ProofBinaryCodec.encode (encode_instance i))=Some i.
Proof. unfold decode_number;rewrite ProofBinaryCodec.roundtrip;cbn [bind];apply instance_roundtrip. Qed.
Theorem universe_complete F i : code_size (encode_instance i)<=F -> In i (universe F).
Proof.
  intro HB;unfold universe;apply in_flat_map;exists (ProofBinaryCodec.encode (encode_instance i));split.
  - apply in_seq;split;[lia|].
    eapply Nat.lt_le_trans;[apply binary_upper|unfold code_limit;apply Nat.pow_le_mono_r;lia].
  - unfold candidates_at;rewrite numbered_roundtrip;apply Nat.leb_le in HB;rewrite HB;left;reflexivity.
Qed.
Theorem universe_fields F i : In i (universe F) -> code_size (encode_instance i)<=F.
Proof.
  unfold universe;rewrite in_flat_map;intros [p [HP HI]];unfold candidates_at in HI.
  destruct (decode_number p) as [j|];[|contradiction].
  destruct (Nat.leb _ _) eqn:E;[destruct HI as [<-|HI];[apply Nat.leb_le,E|contradiction]|contradiction].
Qed.
Lemma candidate_count F p : length (candidates_at F p)<=1.
Proof. unfold candidates_at;destruct (decode_number p);[destruct (Nat.leb _ _)|];cbn [length];lia. Qed.
Theorem universe_count F : length (universe F)<=code_limit F.
Proof.
  unfold universe;rewrite <-(length_seq (code_limit F) 0) at 2.
  generalize (seq 0 (code_limit F));intro xs;induction xs;cbn [flat_map length];[lia|].
  rewrite length_app;pose proof (candidate_count F a);lia.
Qed.
Theorem bounded_complete F j : derivable (fun i=>code_size (encode_instance i)<=F) j ->
  FiniteHornTables.accepts (program (universe F))
    (FiniteHornTables.encode_table (fst (FiniteHornExecution.run (program (universe F))))) (label j)=true.
Proof.
  intro H;apply table_complete;exact (proj1 (monotone _ _ (universe_complete F)) _ H).
Qed.
Corollary bounded_sound F c j : FiniteHornTables.accepts (program (universe F)) c (label j)=true -> meaning j.
Proof.
  intro H;apply own_label.
  pose proof (FiniteHornTables.accepts_sound _ _ _ H) as HD.
  clear H.
  induction HD as [r HR HP IH];apply ground_sound with (instances:=universe F);[exact HR|].
  apply Forall_forall;exact IH.
Qed.
End NormalizedHornUniverse.
Print Assumptions NormalizedHornUniverse.instance_roundtrip.
Print Assumptions NormalizedHornUniverse.universe_complete.
Print Assumptions NormalizedHornUniverse.universe_fields.
Print Assumptions NormalizedHornUniverse.universe_count.
Print Assumptions NormalizedHornUniverse.bounded_complete.
Print Assumptions NormalizedHornUniverse.bounded_sound.
