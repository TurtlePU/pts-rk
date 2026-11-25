(** Parsing costs for the actual standard-program/list serialization. Numeric
    labels reuse the established costed decoder; every list and program node
    is inspected. Both successful and rejected parses have linear work bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitDecoderExecution
  StandardReductionPrograms StandardPullbackTrace.
Import ListNotations.

Module StandardTraceDecoding.
Import ExplicitDecoderExecution.ExplicitDecoderExecution
  StandardReductionPrograms.StandardReductionPrograms StandardPullbackTrace.StandardPullbackTrace.

Fixpoint program_run c : option Program*nat:=add_cost 8 (match c with
  | Pair (Atom TSort) k=>j <~ nat_run k ;; ret (SortProgram j)
  | Pair (Atom TVar) k=>j <~ nat_run k ;; ret (VariableProgram j)
  | Pair (Atom TPi) (Pair k (Pair a b))=>j <~ nat_run k ;;
      p <~ program_run a ;; q <~ program_run b ;; ret (ProductProgram j p q)
  | Pair (Atom TLam) (Pair k (Pair a b))=>j <~ nat_run k ;;
      p <~ program_run a ;; q <~ program_run b ;; ret (LambdaProgram j p q)
  | Pair (Atom TApp) (Pair k (Pair a b))=>j <~ nat_run k ;;
      p <~ program_run a ;; q <~ program_run b ;; ret (ApplicationProgram j p q)
  | _=>fail end).

Theorem program_value : forall c,fst (program_run c)=decode c.
Proof.
  fix IH 1; intro c; destruct c as [tag|a b]; [reflexivity|].
  destruct a as [tag|a a']; [|reflexivity]; destruct tag; try reflexivity.
  - cbn [program_run add_cost fst decode]; rewrite bind_value,nat_value.
    destruct (decode_nat b); reflexivity.
  - cbn [program_run add_cost fst decode]; rewrite bind_value,nat_value.
    destruct (decode_nat b); reflexivity.
  - destruct b as [tag|k rest]; [reflexivity|]; destruct rest as [tag|a b]; [reflexivity|].
    cbn [program_run add_cost fst decode]; rewrite bind_value,nat_value.
    destruct (decode_nat k); [|reflexivity]; cbn [bind].
    rewrite bind_value,IH; destruct (decode a); [|reflexivity]; cbn [bind].
    rewrite bind_value,IH; destruct (decode b); reflexivity.
  - destruct b as [tag|k rest]; [reflexivity|]; destruct rest as [tag|a b]; [reflexivity|].
    cbn [program_run add_cost fst decode]; rewrite bind_value,nat_value.
    destruct (decode_nat k); [|reflexivity]; cbn [bind].
    rewrite bind_value,IH; destruct (decode a); [|reflexivity]; cbn [bind].
    rewrite bind_value,IH; destruct (decode b); reflexivity.
  - destruct b as [tag|k rest]; [reflexivity|]; destruct rest as [tag|a b]; [reflexivity|].
    cbn [program_run add_cost fst decode]; rewrite bind_value,nat_value.
    destruct (decode_nat k); [|reflexivity]; cbn [bind].
    rewrite bind_value,IH; destruct (decode a); [|reflexivity]; cbn [bind].
    rewrite bind_value,IH; destruct (decode b); reflexivity.
Qed.

Theorem program_work : forall c,snd (program_run c)<=16*code_size c.
Proof.
  fix IH 1; intro c; destruct c as [tag|a b];
    [cbn [program_run add_cost fail snd code_size]; lia|].
  destruct a as [tag|a a']; [|cbn [program_run add_cost fail snd code_size]; lia].
  destruct tag; try solve [cbn [program_run add_cost fail snd code_size]; lia].
  1,2: cbn [program_run add_cost snd];
    eapply Nat.le_trans with (m:=8+(1+6*code_size b+1));
      [apply Nat.add_le_mono_l,bind_work; [apply nat_work|intros;cbn [ret snd];reflexivity]|cbn [code_size];lia].
  all: destruct b as [tag|k rest]; [cbn [program_run add_cost fail snd code_size]; lia|];
    destruct rest as [tag|a b]; [cbn [program_run add_cost fail snd code_size]; lia|].
  all: cbn [program_run add_cost snd];
    eapply Nat.le_trans with (m:=8+(1+6*code_size k+(1+16*code_size a+(1+16*code_size b+1))));
      [apply Nat.add_le_mono_l,bind_work; [apply nat_work|intros;apply bind_work;
        [apply IH|intros;apply bind_work;[apply IH|intros;cbn [ret snd];reflexivity]]]|cbn [code_size];lia].
Qed.

Fixpoint decode_trace c : option (list Program):=match c with
  | Atom GEmpty=>Some []
  | Pair a b=>match decode a,decode_trace b with Some p,Some ps=>Some (p::ps)|_,_=>None end
  | _=>None end.

Fixpoint trace_run c : option (list Program)*nat:=add_cost 2 (match c with
  | Atom GEmpty=>ret []
  | Pair a b=>p <~ program_run a ;; ps <~ trace_run b ;; ret (p::ps)
  | _=>fail end).

Theorem trace_value c : fst (trace_run c)=decode_trace c.
Proof.
  induction c as [tag|a IHa b IHb]; [destruct tag; reflexivity|].
  cbn [trace_run add_cost fst decode_trace]; rewrite bind_value,program_value.
  destruct (decode a); [|reflexivity]; cbn [bind].
  rewrite bind_value,IHb; destruct (decode_trace b); reflexivity.
Qed.

Theorem trace_work c : snd (trace_run c)<=24*code_size c.
Proof.
  induction c as [tag|a IHa b IHb]; [destruct tag; cbn [trace_run add_cost fail ret snd code_size]; lia|].
  cbn [trace_run add_cost snd];
    assert (H : snd (bind_run (program_run a) (fun p=>bind_run (trace_run b) (fun ps=>ret (p::ps))))<=
      16*code_size a+24*code_size b+3)
      by (eapply Nat.le_trans; [apply bind_work; [apply program_work|intros;apply bind_work;
          [exact IHb|intros;cbn [ret snd];reflexivity]]|lia]); cbn [code_size]; lia.
Qed.

Theorem trace_roundtrip ps : decode_trace (encode_trace ps)=Some ps.
Proof. induction ps; cbn [encode_trace decode_trace]; [reflexivity|now rewrite roundtrip,IHps]. Qed.

End StandardTraceDecoding.
Print Assumptions StandardTraceDecoding.program_value.
Print Assumptions StandardTraceDecoding.program_work.
Print Assumptions StandardTraceDecoding.trace_value.
Print Assumptions StandardTraceDecoding.trace_work.
Print Assumptions StandardTraceDecoding.trace_roundtrip.
