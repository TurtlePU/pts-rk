(** Ground rules for the EXISTING auxiliary judgments and weak readbacks.
    Readback computation is exposed as individual premises; local guards
    never invoke complete normalization. The original PTS/checker is unchanged. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  NativeProofCodes CertificateAdequacy PositiveNormalizationCertificates PositiveNormalizationSerialization
  PositiveNormalizationReadback NormalizedTypeJudgments ProofBinaryCodec FiniteHornClosure FiniteHornExecution.
Import ListNotations.
Module NormalizedHornRules.
Import ExplicitRuleCodes.ExplicitRuleCodes NativeProofCodes.NativeProofCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  PositiveNormalizationReadback.PositiveNormalizationReadback.
Import ListNotations.

Inductive fact : Type:=
| Judgment : judgment->fact
| ReadNormal {n} : Term nat n->NCert->Term nat n->fact
| ReadAtomic {n} : Term nat n->ACert->Term nat n->fact.
Definition meaning j:=match j with
| Judgment (ContextJudgment G)=>inhabited (NormalizedTypeJudgments.wf G)
| Judgment (TypingJudgment G t T)=>inhabited (NormalizedTypeJudgments.typ G t T)
| Judgment (EqualityJudgment _ _ _ _)=>False
| ReadNormal t d v=>readN t d=Some v
| ReadAtomic t d v=>readA t d=Some v
end.
Definition context {n} (G:Ctx nat n):=Judgment (ContextJudgment G).
Definition typing {n} (G:Ctx nat n) t T:=Judgment (TypingJudgment G t T).
Definition encode_fact j:=match j with
| Judgment j=>Pair (Atom CVar) (encode_judgment j)
| @ReadNormal n t d v=>Pair (Atom CAbstraction)
    (Pair (encode_nat n) (Pair (encode_term t) (Pair (encodeN d) (encode_term v))))
| @ReadAtomic n t d v=>Pair (Atom CApplication)
    (Pair (encode_nat n) (Pair (encode_term t) (Pair (encodeA d) (encode_term v))))
end.
Definition decode_fact c:=match c with
| Pair (Atom CVar) j=>j<-decode_judgment j;;Some (Judgment j)
| Pair (Atom CAbstraction) (Pair n (Pair t (Pair d v)))=>
    n<-decode_nat n;;t<-decode_term t n;;d<-decodeN d;;v<-decode_term v n;;Some (ReadNormal t d v)
| Pair (Atom CApplication) (Pair n (Pair t (Pair d v)))=>
    n<-decode_nat n;;t<-decode_term t n;;d<-decodeA d;;v<-decode_term v n;;Some (ReadAtomic t d v)
| _=>None end.
Theorem fact_roundtrip j : decode_fact (encode_fact j)=Some j.
Proof.
  destruct j;cbn [encode_fact decode_fact];try (rewrite judgment_roundtrip;reflexivity).
  all:rewrite nat_roundtrip;cbn [bind];rewrite term_roundtrip;cbn [bind].
  - rewrite ncert_roundtrip;cbn [bind];rewrite term_roundtrip;reflexivity.
  - rewrite acert_roundtrip;cbn [bind];rewrite term_roundtrip;reflexivity.
Qed.
Definition label j:=ProofBinaryCodec.encode (encode_fact j).
Lemma label_injective j k : label j=label k -> j=k.
Proof.
  intro E;apply ProofBinaryCodec.encode_injective in E.
  pose proof (fact_roundtrip j);rewrite E,fact_roundtrip in H;congruence.
Qed.
Definition holds_label x:=exists j,label j=x /\ meaning j.
Lemma own_label j : holds_label (label j) <-> meaning j.
Proof. split;[intros [k [E H]];apply label_injective in E;subst;exact H|intro H;exists j;auto]. Qed.

Inductive instance : Type:=
| HEmpty
| HExtend {n} (G:Ctx nat n) (A:Term nat n) (a:nat)
| HSort {n} (G:Ctx nat n) (i:nat)
| HVariable {n} (G:Ctx nat n) (i:Fin n)
| HProduct {n} (G:Ctx nat n) (Ann:Term nat n) (B:Term nat (S n)) (A:Term nat n) (da:NCert) (a b:nat)
| HLambda {n} (G:Ctx nat n) (Ann:Term nat n) (t:Term nat (S n)) (A:Term nat n) (B:Term nat (S n)) (da:NCert) (a b:nat)
| HApplication {n} (G:Ctx nat n) (f u A:Term nat n) (B:Term nat (S n)) (C:Term nat n) (du:NCert) (U:Term nat n) (a b:nat) (dc:NCert)
| NormalAtomic {n} (t:Term nat n) (d:ACert) (v:Term nat n)
| NormalLambda {n} (A:Term nat n) (b:Term nat (S n)) (A':Term nat n) (b':Term nat (S n)) (da db:NCert)
| NormalExpand {n} (t:Term nat n) (w:WCert) (q:NCert) (u v:Term nat n)
| AtomicSort (n i:nat)
| AtomicVariable n (i:Fin n)
| AtomicProduct {n} (A:Term nat n) (B:Term nat (S n)) (A':Term nat n) (B':Term nat (S n)) (da db:NCert)
| AtomicApplication {n} (f u f' u':Term nat n) (df:ACert) (du:NCert).
Definition output i:=match i with
| HEmpty=>context ε
| HExtend G A a=>context (G&A)
| HSort G i=>typing G (𝓤 i) (𝓤 0)
| HVariable G i=>typing G (var i) (G!!i)
| HProduct G Ann B A da a b=>typing G (Π Ann B) (𝓤 (Nat.max (S a) b))
| HLambda G Ann t A B da a b=>typing G (lam Ann t) (Π A B)
| HApplication G f u A B C du U a b dc=>typing G (app f u) C
| NormalAtomic t d v=>ReadNormal t (NAtomic d) v
| NormalLambda A b A' b' da db=>ReadNormal (lam A b) (NLambda da db) (lam A' b')
| NormalExpand t w q u v=>ReadNormal t (NExpand w q) v
| AtomicSort n i=>ReadAtomic (@𝓤 nat n i) ASort (𝓤 i)
| AtomicVariable n i=>ReadAtomic (var i) AVar (var i)
| AtomicProduct A B A' B' da db=>ReadAtomic (Π A B) (AProduct da db) (Π A' B')
| AtomicApplication f u f' u' df du=>ReadAtomic (app f u) (AApplication df du) (app f' u')
end.
Definition inputs i:=match i with
| HEmpty=>[]
| HExtend G A a=>[typing G A (𝓤 a)]
| HSort G i|HVariable G i=>[context G]
| HProduct G Ann B A da a b=>[typing G Ann (𝓤 a);ReadNormal Ann da A;typing (G&A) B (𝓤 b)]
| HLambda G Ann t A B da a b=>[typing G Ann (𝓤 a);ReadNormal Ann da A;
    typing G A (𝓤 a);typing (G&A) B (𝓤 b);typing (G&A) t B]
| HApplication G f u A B C du U a b dc=>[typing G f (Π A B);typing G u A;typing G U A;
    typing G A (𝓤 a);typing (G&A) B (𝓤 b);typing G C (𝓤 b);
    ReadNormal u du U;ReadNormal (subst B U) dc C]
| NormalAtomic t d v=>[ReadAtomic t d v]
| NormalLambda A b A' b' da db=>[ReadNormal A da A';ReadNormal b db b']
| NormalExpand t w q u v=>[ReadNormal u q v]
| AtomicSort _ _|AtomicVariable _ _=>[]
| AtomicProduct A B A' B' da db=>[ReadNormal A da A';ReadNormal B db B']
| AtomicApplication f u f' u' df du=>[ReadAtomic f df f';ReadNormal u du u']
end.
Definition valid i:=match i with
| HExtend _ A _=>normalb A
| HLambda _ _ _ _ B _ _ _=>normalb B
| HApplication _ _ _ _ _ C _ _ _ _ _=>normalb C
| NormalExpand t w q u v=>match witness_target t w with Some t'=>term_eqb t' u|None=>false end
| _=>true end.
Theorem rule_sound i : valid i=true -> Forall meaning (inputs i) -> meaning (output i).
Proof.
  destruct i;cbn [valid inputs output meaning context typing];intros HV HP.
  all:repeat match goal with H:Forall _ (_::_) |- _=>inversion H;subst;clear H end.
  all:cbn [meaning context typing] in *.
  all:repeat match goal with H:inhabited _ |- _=>destruct H end.
  - constructor;apply NormalizedTypeJudgments.wf_empty.
  - constructor;eapply NormalizedTypeJudgments.wf_extend;eassumption.
  - constructor;apply NormalizedTypeJudgments.typ_sort;assumption.
  - constructor;apply NormalizedTypeJudgments.typ_variable;assumption.
  - constructor;eapply NormalizedTypeJudgments.typ_product;eassumption.
  - constructor;eapply NormalizedTypeJudgments.typ_lambda;eassumption.
  - constructor;eapply NormalizedTypeJudgments.typ_application;eassumption.
  - assumption.
  - cbn [readN];repeat match goal with H:readN _ _=Some _ |- _=>rewrite H end;reflexivity.
  - cbn [readN];destruct (witness_target t w) eqn:E;[|discriminate].
    apply term_eqb_correct in HV;subst;assumption.
  - reflexivity.
  - reflexivity.
  - cbn [readA];repeat match goal with H:readN _ _=Some _ |- _=>rewrite H end;reflexivity.
  - cbn [readA];repeat match goal with H:readA _ _=Some _ |- _=>rewrite H end;
      repeat match goal with H:readN _ _=Some _ |- _=>rewrite H end;reflexivity.
Qed.
Definition ground i:=FiniteHornClosure.Rule (label (output i)) (map label (inputs i)).
Definition program instances:=map ground (filter valid instances).
Theorem ground_sound instances r : In r (program instances) ->
  Forall holds_label (FiniteHornClosure.premises r) -> holds_label (FiniteHornClosure.conclusion r).
Proof.
  unfold program;rewrite in_map_iff;intros [i [<- HI]] HP;apply filter_In in HI as [_ HV].
  cbn [ground FiniteHornClosure.conclusion FiniteHornClosure.premises] in *.
  apply own_label,rule_sound;[exact HV|].
  apply Forall_forall;intros j HJ;apply own_label.
  apply (proj1 (Forall_forall _ _) HP),in_map,HJ.
Qed.
Theorem table_sound instances rows : FiniteHornExecution.table (program instances) rows ->
  Forall holds_label (FiniteHornClosure.heads rows).
Proof.
  intro HT;induction HT;cbn [FiniteHornClosure.heads];[constructor|].
  constructor;[|exact IHHT];apply ground_sound with (instances:=instances);[exact H|].
  apply FiniteHornClosure.enabled_spec in H0;apply Forall_forall;intros x HX.
  apply (proj1 (Forall_forall _ _) IHHT),H0,HX.
Qed.
Corollary result_sound instances j :
  In (label j) (FiniteHornClosure.heads (fst (FiniteHornExecution.run (program instances)))) -> meaning j.
Proof.
  intro H;apply own_label;apply (proj1 (Forall_forall _ _)
    (table_sound _ _ (FiniteHornExecution.run_table (program instances)))),H.
Qed.
End NormalizedHornRules.
Print Assumptions NormalizedHornRules.fact_roundtrip.
Print Assumptions NormalizedHornRules.rule_sound.
Print Assumptions NormalizedHornRules.ground_sound.
Print Assumptions NormalizedHornRules.result_sound.
