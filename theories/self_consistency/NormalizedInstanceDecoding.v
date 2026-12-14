(** Actual decoding of every normalized Horn rule, with all failure branches.
    Successful decoding is a partial inverse, permitting the size gate to
    inspect the original code instead of re-encoding a parsed instance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization ExplicitDecoderExecution
  NormalizedHornRules NormalizedHornUniverse NormalizedScriptDecoding.
Module NormalizedInstanceDecoding.
Import ListNotations ContextLookupCodes.ContextLookupCodes
  PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization
  ExplicitDecoderExecution.ExplicitDecoderExecution
  NormalizedHornRules.NormalizedHornRules NormalizedHornUniverse.NormalizedHornUniverse
  NormalizedScriptDecoding.NormalizedScriptDecoding.
Definition fields_run k xs : option instance*nat:=add_cost 32 (match k,xs with
| 0,[]=>ret HEmpty
| 1,[n;G;A;a]=>n<~nat_run n;;G<~context_run G n;;A<~term_run A n;;a<~nat_run a;;ret (@HExtend n G A a)
| 2,[n;G;i]=>n<~nat_run n;;G<~context_run G n;;i<~nat_run i;;ret (@HSort n G i)
| 3,[n;G;i]=>n<~nat_run n;;G<~context_run G n;;i<~nat_run i;;i<~fin_run n i;;ret (@HVariable n G i)
| 4,[n;G;Ann;B;A;da;a;b]=>n<~nat_run n;;G<~context_run G n;;Ann<~term_run Ann n;;B<~term_run B (S n);;A<~term_run A n;;da<~normal_run da;;a<~nat_run a;;b<~nat_run b;;ret (@HProduct n G Ann B A da a b)
| 5,[n;G;Ann;t;A;B;da;a;b]=>n<~nat_run n;;G<~context_run G n;;Ann<~term_run Ann n;;t<~term_run t (S n);;A<~term_run A n;;B<~term_run B (S n);;da<~normal_run da;;a<~nat_run a;;b<~nat_run b;;ret (@HLambda n G Ann t A B da a b)
| 6,[n;G;f;u;A;B;C;du;U;a;b;dc]=>n<~nat_run n;;G<~context_run G n;;f<~term_run f n;;u<~term_run u n;;A<~term_run A n;;B<~term_run B (S n);;C<~term_run C n;;du<~normal_run du;;U<~term_run U n;;a<~nat_run a;;b<~nat_run b;;dc<~normal_run dc;;ret (@HApplication n G f u A B C du U a b dc)
| 7,[n;t;d;v]=>n<~nat_run n;;t<~term_run t n;;d<~atomic_run d;;v<~term_run v n;;ret (@NormalAtomic n t d v)
| 8,[n;A;b;A';b';da;db]=>n<~nat_run n;;A<~term_run A n;;b<~term_run b (S n);;A'<~term_run A' n;;b'<~term_run b' (S n);;da<~normal_run da;;db<~normal_run db;;ret (@NormalLambda n A b A' b' da db)
| 9,[n;t;w;q;u;v]=>n<~nat_run n;;t<~term_run t n;;w<~weak_run w;;q<~normal_run q;;u<~term_run u n;;v<~term_run v n;;ret (@NormalExpand n t w q u v)
| 10,[n;i]=>n<~nat_run n;;i<~nat_run i;;ret (@AtomicSort n i)
| 11,[n;i]=>n<~nat_run n;;i<~nat_run i;;i<~fin_run n i;;ret (@AtomicVariable n i)
| 12,[n;A;B;A';B';da;db]=>n<~nat_run n;;A<~term_run A n;;B<~term_run B (S n);;A'<~term_run A' n;;B'<~term_run B' (S n);;da<~normal_run da;;db<~normal_run db;;ret (@AtomicProduct n A B A' B' da db)
| 13,[n;f;u;f';u';df;du]=>n<~nat_run n;;f<~term_run f n;;u<~term_run u n;;f'<~term_run f' n;;u'<~term_run u' n;;df<~atomic_run df;;du<~normal_run du;;ret (@AtomicApplication n f u f' u' df du)
| _,_=>fail end).

Ltac values := repeat first [reflexivity|apply bind_agrees;
  [first [apply nat_value|apply context_value|apply term_value|apply fin_value|
    apply NormalizedScriptDecoding.values]|intro]].
Ltac value_shapes := first [solve [cbn [fields_run add_cost fst decode_fields];values]|
  match goal with xs:list code|-_=>destruct xs;value_shapes end].
Ltac value_rules fuel k := lazymatch fuel with
  | 0=>cbn [fields_run add_cost fst decode_fields];reflexivity
  | S ?f=>destruct k as [|k];[value_shapes|value_rules f k] end.
Theorem fields_value k xs : fst (fields_run k xs)=decode_fields k xs.
Proof. value_rules 14 k. Qed.

Definition field_budget L:=128*(2^L+L+2)^3.
Ltac numeric L := unfold field_budget;let M:=fresh "M" in
  set (M:=2^L+L+2) in *;
  assert (HL:L<=M) by (unfold M;lia);
  assert (HE:2^L+1<=M) by (unfold M;lia);
  clearbody M;cbn [Nat.pow];nia.
Lemma context_field c n L : code_size c<=L->snd (context_run c n)<=field_budget L.
Proof. intro H;eapply Nat.le_trans;[apply context_work|].
  pose proof (Nat.pow_le_mono_l (code_size c+1) (2^L+L+2) 3 ltac:(lia)) as HP.
  unfold field_budget;lia. Qed.
Lemma term_field c n L : code_size c<=L->n<=2^L+1->snd (term_run c n)<=field_budget L.
Proof. intros H Hn;eapply Nat.le_trans;[apply term_work|].
  numeric L. Qed.
Ltac leaf_work L := first [
  eapply Nat.le_trans;[apply nat_work|numeric L]|
  apply context_field;lia|apply term_field;lia|
  eapply Nat.le_trans;[apply fin_work|numeric L]|
  eapply Nat.le_trans;[apply NormalizedScriptDecoding.work|numeric L]].
Ltac parser_work L := lazymatch goal with
  | |- snd (bind_run _ _)<=_=>apply bind_work with (R:=field_budget L);
    [leaf_work L|let x:=fresh "x" in let H:=fresh "Hparse" in intros x H;
      try match type of H with fst (nat_run ?c)=Some ?n=>
        let Hn:=fresh "Hnumber" in assert (Hn:n<=2^L) by
          (eapply Nat.le_trans;[exact (nat_bound c n H)|apply Nat.pow_le_mono_r;lia]) end;
      parser_work L]
  | |- snd (ret _)<=_=>cbn [ret snd];reflexivity end.
Ltac work_shapes L := first [solve [
  cbn [fields_run add_cost snd];cbn [fields_size] in *;
  first [cbn [ret fail snd];numeric L|
    eapply Nat.le_trans with (m:=32+_);[apply Nat.add_le_mono_l;parser_work L|
      numeric L]]]|
  match goal with xs:list code|-_=>destruct xs;work_shapes L end].
Ltac work_rules fuel k L := lazymatch fuel with
  | 0=>cbn [fields_run add_cost fail snd];cbn [Nat.pow];nia
  | S ?f=>destruct k as [|k];[work_shapes L|work_rules f k L] end.
Theorem fields_work k xs L : fields_size xs<=L->
  snd (fields_run k xs)<=4096*(2^L+L+2)^3.
Proof. intro H;work_rules 14 k L. Qed.

Ltac exact_branch := cbn [decode_fields] in *;intros i H;try discriminate;
  parse_options H;inversion H;subst i;cbn [encode_instance];
  repeat match goal with
  | E:decode_fin ?n ?k=Some ?v|-_=>rewrite (fin_decode_number n k v E);clear E
  | E:decode_nat ?c=Some ?n|-_=>rewrite (nat_decode_encode c n E);clear E
  | E:decode_ctx ?c ?n=Some ?G|-_=>rewrite (ctx_decode_encode c n G E);clear E
  | E:decode_term ?c ?n=Some ?t|-_=>rewrite (term_decode_encode c n t E);clear E
  | E:decodeN ?c=Some ?d|-_=>rewrite (proj1 (exact_codes c) d E);clear E
  | E:decodeA ?c=Some ?d|-_=>rewrite (proj1 (proj2 (exact_codes c)) d E);clear E
  | E:decodeW ?c=Some ?d|-_=>rewrite (proj2 (proj2 (exact_codes c)) d E);clear E
  end;reflexivity.
Ltac exact_shapes := first [solve [exact_branch]|
  match goal with xs:list code|-_=>destruct xs;exact_shapes end].
Ltac exact_rules fuel k := lazymatch fuel with
  | 0=>cbn [decode_fields];intros;discriminate
  | S ?f=>destruct k as [|k];[exact_shapes|exact_rules f k] end.
Theorem fields_exact k xs : forall i,decode_fields k xs=Some i->
  encode_instance i=Pair (encode_nat k) (ExplicitRuleCodes.encode_list xs).
Proof. exact_rules 14 k. Qed.

Definition instance_run c:=match c with
  | Pair k xs=>k <~ nat_run k ;; xs <~ list_run xs ;; fields_run k xs
  | _=>fail end.
Theorem instance_value c : fst (instance_run c)=decode_instance c.
Proof. destruct c;[reflexivity|];cbn [instance_run decode_instance];
  apply bind_agrees;[apply nat_value|intro];apply bind_agrees;[apply list_value|intro;apply fields_value]. Qed.
Theorem instance_work c : snd (instance_run c)<=(128*64)*(2^(code_size c)+code_size c+2)^3.
Proof.
  destruct c as [t|k xs];[cbn [instance_run fail snd code_size Nat.pow];lia|].
  set (L:=code_size (Pair k xs)).
  cbn [instance_run];eapply Nat.le_trans;[apply bind_work;[apply nat_work|]|].
  - intros tag Htag;apply bind_work;[apply list_work|].
    intros args Hargs;apply fields_work with (L:=L);pose proof (list_size xs args Hargs);unfold L;cbn [code_size];lia.
  - fold L;assert (HK:code_size k<=L) by (unfold L;cbn [code_size];lia).
    assert (HX:code_size xs<=L) by (unfold L;cbn [code_size];lia).
    numeric L.
Qed.
Lemma list_exact c : forall xs,ExplicitRuleCodes.decode_list c=Some xs->ExplicitRuleCodes.encode_list xs=c.
Proof. induction c as [t|a IHa b IHb];intros xs H;[destruct t;inversion H;reflexivity|].
  cbn [ExplicitRuleCodes.decode_list] in H;parse_options H;inversion H;subst;
    cbn [ExplicitRuleCodes.encode_list];f_equal;eapply IHb;reflexivity. Qed.
Theorem instance_exact c i : decode_instance c=Some i->encode_instance i=c.
Proof. destruct c as [t|k xs];[discriminate|];cbn [decode_instance];intro H;
  parse_options H;rewrite (fields_exact _ _ _ H);f_equal;
    [eapply nat_decode_encode|eapply list_exact];eassumption. Qed.
End NormalizedInstanceDecoding.
Print Assumptions NormalizedInstanceDecoding.fields_value.
Print Assumptions NormalizedInstanceDecoding.fields_work.
Print Assumptions NormalizedInstanceDecoding.instance_value.
Print Assumptions NormalizedInstanceDecoding.instance_work.
Print Assumptions NormalizedInstanceDecoding.instance_exact.
