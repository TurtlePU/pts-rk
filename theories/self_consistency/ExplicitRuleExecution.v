(** Costed decoding of every original explicit-source rule instance. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.NormalizationComplexity Require Import Bounds Runtime.
From PTSrk.SelfConsistency Require Import StructuralCodes ContextLookupCodes ExplicitRuleCodes ExplicitDecoderExecution
  ExplicitSourceSize CertificateMass CertificateEndpointCost CertificateLookupCost.
Import ListNotations.
Module ExplicitRuleExecution.
Import ExplicitRuleCodes.ExplicitRuleCodes ExplicitDecoderExecution.ExplicitDecoderExecution
  ExplicitSourceSize.ExplicitSourceSize CertificateMass.CertificateMass
  CertificateEndpointCost.CertificateEndpointCost CertificateLookupCost.CertificateLookupCost.
Definition fields_run (k:nat)(xs:list code):option instance*nat:=add_cost 32(
  match k,xs with
  | 0,[] => ret REmpty
  | 1,[n;G;A;a] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; a <~ nat_run a ;; ret (RExtend G A a)
  | 2,[n;G;i] => n <~ nat_run n ;; G <~ context_run G n ;;
      i <~ nat_run i ;; ret (RSort G i)
  | 3,[n;G;i] => n <~ nat_run n ;; G <~ context_run G n ;;
      i <~ nat_run i ;; i <~ fin_run n i ;; ret (RVariable G i)
  | 4,[n;G;A;B;a;b] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; B <~ term_run B (S n) ;;
      a <~ nat_run a ;; b <~ nat_run b ;; ret (RProduct G A B a b)
  | 5,[n;G;A;B;t;a;b] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; B <~ term_run B (S n) ;; t <~ term_run t (S n) ;;
      a <~ nat_run a ;; b <~ nat_run b ;; ret (RLambda G A B t a b)
  | 6,[n;G;A;B;f;u] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; B <~ term_run B (S n) ;; f <~ term_run f n ;;
      u <~ term_run u n ;; ret (RApplication G A B f u)
  | 7,[n;G;t;A;B;a] => n <~ nat_run n ;; G <~ context_run G n ;;
      t <~ term_run t n ;; A <~ term_run A n ;; B <~ term_run B n ;;
      a <~ nat_run a ;; ret (RConversion G t A B a)
  | 8,[n;G;t;A] => n <~ nat_run n ;; G <~ context_run G n ;;
      t <~ term_run t n ;; A <~ term_run A n ;; ret (RReflexivity G t A)
  | 9,[n;G;t;u;A] => n <~ nat_run n ;; G <~ context_run G n ;;
      t <~ term_run t n ;; u <~ term_run u n ;; A <~ term_run A n ;;
      ret (RSymmetry G t u A)
  | 10,[n;G;t;u;v;A] => n <~ nat_run n ;; G <~ context_run G n ;;
      t <~ term_run t n ;; u <~ term_run u n ;; v <~ term_run v n ;;
      A <~ term_run A n ;; ret (RTransitivity G t u v A)
  | 11,[n;G;A;B;t;u;a;b] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; B <~ term_run B (S n) ;; t <~ term_run t (S n) ;;
      u <~ term_run u n ;; a <~ nat_run a ;; b <~ nat_run b ;;
      ret (RBeta G A B t u a b)
  | 12,[n;G;A;A';B;B';a;b] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; A' <~ term_run A' n ;;
      B <~ term_run B (S n) ;; B' <~ term_run B' (S n) ;;
      a <~ nat_run a ;; b <~ nat_run b ;; ret (RProductEquality G A A' B B' a b)
  | 13,[n;G;A;A';B;t;t';a;b] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; A' <~ term_run A' n ;; B <~ term_run B (S n) ;;
      t <~ term_run t (S n) ;; t' <~ term_run t' (S n) ;;
      a <~ nat_run a ;; b <~ nat_run b ;; ret (RLambdaEquality G A A' B t t' a b)
  | 14,[n;G;A;B;f;f';u;u'] => n <~ nat_run n ;; G <~ context_run G n ;;
      A <~ term_run A n ;; B <~ term_run B (S n) ;;
      f <~ term_run f n ;; f' <~ term_run f' n ;; u <~ term_run u n ;;
      u' <~ term_run u' n ;; ret (RApplicationEquality G A B f f' u u')
  | 15,[n;G;t;u;A;B;a] => n <~ nat_run n ;; G <~ context_run G n ;;
      t <~ term_run t n ;; u <~ term_run u n ;; A <~ term_run A n ;;
      B <~ term_run B n ;; a <~ nat_run a ;; ret (REqualityConversion G t u A B a)
  | _,_ => fail
  end).
Ltac values :=
  repeat first[reflexivity|apply bind_agrees;
    [first[apply nat_value|apply context_value|apply term_value|apply fin_value]|intro]].
Ltac value_shapes :=
  first[solve[cbn [fields_run add_cost fst decode_fields];values]|
    match goal with xs:list code|-_=>destruct xs;value_shapes end].
Ltac value_rules fuel k :=
  lazymatch fuel with 0=>cbn [fields_run add_cost fst decode_fields];reflexivity
  |S ?fuel'=>destruct k as[|k];[value_shapes|value_rules fuel' k]end.
Theorem fields_value k xs:fst(fields_run k xs)=decode_fields k xs.
Proof. value_rules 16 k. Qed.

Definition field_budget L:=128*(L+1)^3.
Lemma context_field c n L:code_size c<=L->snd(context_run c n)<=field_budget L.
Proof.
  intro H;eapply Nat.le_trans;[apply context_work|unfold field_budget].
  assert(HP:(code_size c+1)^3<=(L+1)^3)by(apply Nat.pow_le_mono_l;lia);lia.
Qed.
Lemma term_field c n L:code_size c<=L->n<=L+1->snd(term_run c n)<=field_budget L.
Proof.
  intros HC HN;eapply Nat.le_trans;[apply term_work|].
  eapply Nat.le_trans with(m:=64*(L+1)^2);[cbn [Nat.pow];nia|].
  assert(HP:(L+1)^2<=(L+1)^3)by(apply Nat.pow_le_mono_r;lia);unfold field_budget;lia.
Qed.
Ltac leaf_work L:=
  first[
    eapply Nat.le_trans;[apply nat_work|unfold field_budget;cbn [Nat.pow];nia]|
    apply context_field;lia|
    apply term_field;lia|
    eapply Nat.le_trans;[apply fin_work|unfold field_budget;cbn [Nat.pow];nia]].
Ltac parser_work L:=
  lazymatch goal with
  | |- snd(bind_run _ _) <= _=>
    apply bind_work with(R:=field_budget L);
    [leaf_work L|let x:=fresh "x" in let H:=fresh "Hparse" in intros x H;
      try match type of H with fst(context_run ?g ?n)=Some ?G=>
        let Hn:=fresh "Hscope" in pose proof(context_scope g n G H)as Hn end;
      parser_work L]
  | |- snd(ret _) <= _=>cbn [ret snd];reflexivity
  end.
Ltac work_shapes L:=
  first[solve[
    cbn [fields_run add_cost snd];cbn [fields_size] in *;
    first[cbn [ret fail snd];unfold field_budget;cbn [Nat.pow];nia|
      eapply Nat.le_trans with(m:=32+_);[apply Nat.add_le_mono_l;parser_work L|
        unfold field_budget;cbn [Nat.pow];nia]]]|
    match goal with xs:list code|-_=>destruct xs;work_shapes L end].
Ltac work_rules fuel k L:=
  lazymatch fuel with 0=>cbn [fields_run add_cost fail snd];cbn [Nat.pow];nia
  |S ?fuel'=>destruct k as[|k];[work_shapes L|work_rules fuel' k L]end.
Theorem fields_work k xs L:fields_size xs<=L->snd(fields_run k xs)<=(64*64)*(L+1)^4.
Proof. intro Hsize;work_rules 16 k L.
Qed.

Definition instance_run c:=match c with
  Pair k xs=>k <~ nat_run k ;; xs <~ list_run xs ;; fields_run k xs
  |_=>fail end.
Theorem instance_value c:fst(instance_run c)=decode_instance c.
Proof.
  destruct c;[reflexivity|];cbn [instance_run decode_instance];apply bind_agrees;[apply nat_value|intro];
    apply bind_agrees;[apply list_value|intro;apply fields_value].
Qed.
Theorem instance_work c:snd(instance_run c)<=(128*64)*(code_size c+1)^4.
Proof.
  destruct c as[t|k xs];[cbn [instance_run fail snd code_size Nat.pow];lia|].
  cbn [instance_run];eapply Nat.le_trans;[apply bind_work;[apply nat_work|]|].
  - intros tag Htag;apply bind_work;[apply list_work|].
    intros args Hargs;apply fields_work with(L:=code_size xs);pose proof(list_size xs args Hargs);lia.
  - cbn [code_size Nat.pow];nia.
Qed.
Definition conclusion_run r:judgment*nat:=
  match r with
  | REmpty=>(ContextJudgment ε,16)
  | RExtend G A a=>(ContextJudgment(G&A),16)
  | RSort G i=>(TypingJudgment G(𝓤 i)(𝓤 0),16)
  | RVariable G i=>let a:=lookup_run G i in(TypingJudgment G(var i)(fst a),16+snd a)
  | RProduct G A B a b=>(TypingJudgment G(Π A B)(𝓤(Nat.max(S a)b)),16)
  | RLambda G A B t a b=>(TypingJudgment G(lam A t)(Π A B),16)
  | RApplication G A B f u=>let b:=substCosted B u in(TypingJudgment G(app f u)(fst b),16+snd b)
  | RConversion G t A B a=>(TypingJudgment G t B,16)
  | RReflexivity G t A=>(EqualityJudgment G t t A,16)
  | RSymmetry G t u A=>(EqualityJudgment G u t A,16)
  | RTransitivity G t u v A=>(EqualityJudgment G t v A,16)
  | RBeta G A B t u a b=>let tr:=substCosted t u in let br:=substCosted B u in
      (EqualityJudgment G(app(lam A t)u)(fst tr)(fst br),16+snd tr+snd br)
  | RProductEquality G A A' B B' a b=>(EqualityJudgment G(Π A B)(Π A' B')(𝓤(Nat.max(S a)b)),16)
  | RLambdaEquality G A A' B t t' a b=>(EqualityJudgment G(lam A t)(lam A' t')(Π A B),16)
  | RApplicationEquality G A B f f' u u'=>let b:=substCosted B u in
      (EqualityJudgment G(app f u)(app f' u')(fst b),16+snd b)
  | REqualityConversion G t u A B a=>(EqualityJudgment G t u B,16)
  end.
Theorem conclusion_value r:fst(conclusion_run r)=conclusion r.
Proof. destruct r;cbn [conclusion_run conclusion fst];rewrite ?lookup_value,?substCosted_correct;reflexivity. Qed.
Theorem conclusion_work r M:instance_mass r<=M->snd(conclusion_run r)<=32*(M+1)^4.
Proof.
  destruct r;intro HM;cbn [conclusion_run instance_mass snd] in *;
    assert(HP:1<=(M+1)^4)by(change(1^4<=(M+1)^4);apply Nat.pow_le_mono_l;lia);
    try lia.
  all: repeat match goal with |-context[@snd ?Ty nat (@substCosted ?n ?t ?u)]=>
    let H:=fresh "HS" in let z:=fresh "z" in let E:=fresh "E" in
    pose proof(subst_work_envelope n t u M ltac:(lia) ltac:(lia))as H;
    remember(@snd Ty nat (@substCosted n t u))as z eqn:E in *;clear E
  end.
  all: try lia.
  match goal with |-context[snd(lookup_run ?G ?i)]=>
    pose proof(lookup_work _ G M i ltac:(lia))as Hlookup end.
  cbn [Nat.pow] in *;nia.
Qed.

(** The fixed premise blocks have at most four entries and contain only
    constructor applications to rule fields. Thirty-two operations cover
    dispatch, allocation and field projection in every block. *)
Definition premises_run r:list judgment*nat:=(premises r,32).
Theorem premises_value r:fst(premises_run r)=premises r.
Proof. reflexivity. Qed.
Theorem premises_length r:length(premises r)<=4.
Proof. destruct r;cbn [premises length];lia. Qed.

End ExplicitRuleExecution.
Print Assumptions ExplicitRuleExecution.fields_value.
Print Assumptions ExplicitRuleExecution.fields_work.
Print Assumptions ExplicitRuleExecution.instance_value.
Print Assumptions ExplicitRuleExecution.instance_work.
Print Assumptions ExplicitRuleExecution.conclusion_value.
Print Assumptions ExplicitRuleExecution.conclusion_work.
