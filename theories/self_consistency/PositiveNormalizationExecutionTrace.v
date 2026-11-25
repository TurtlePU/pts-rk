(** Finite main-call traces and their literal finite-alphabet encoding.
    Every stored field contributes to the volume. Primitive operation charges
    remain separate; these are data-size facts, not native auxiliary-witness,
    bit-runtime, or internal-admission bounds. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes.
Import ListNotations.

Module PositiveNormalizationExecutionTrace.
Inductive call_kind := AppCall | NormalCall | AtomicCall | StepCall.
Inductive history := Call : call_kind -> list code -> list history -> history.

Fixpoint history_calls (h : history) : nat :=
  match h with Call _ _ cs =>
    S ((fix go (xs : list history) : nat :=
      match xs with [] => 0 | x::xs => history_calls x + go xs end) cs)
  end.
Fixpoint history_volume (h : history) : nat :=
  match h with Call _ fs cs =>
    fold_right (fun c n => code_size c+n) 0 fs +
    (fix go (xs : list history) : nat :=
      match xs with [] => 0 | x::xs => history_volume x + go xs end) cs
  end.
Fixpoint history_peak (h : history) : nat :=
  match h with Call _ fs cs =>
    Nat.max (fold_right (fun c n => code_size c+n) 0 fs)
    ((fix go (xs : list history) : nat :=
      match xs with [] => 0 | x::xs => Nat.max (history_peak x) (go xs) end) cs)
  end.

Record run (A : Type) := Run {
  outcome : option A;
  execution : history;
  primitive_charge : nat
}.
Arguments Run {A}.
Arguments outcome {A}.
Arguments execution {A}.
Arguments primitive_charge {A}.

Definition main_calls {A} (r : run A) := history_calls (execution r).
Definition field_volume {A} (r : run A) := history_volume (execution r).
Definition field_peak {A} (r : run A) := history_peak (execution r).
Definition child {A} (r : run A) := (execution r, primitive_charge r).
Definition wrap {A} k fs (out : option A) local (cs : list (history*nat)) : run A :=
  Run out (Call k fs (map fst cs))
    (local + fold_right (fun c n => snd c+n) 0 cs).

Definition encode_kind k : code := Atom
  (match k with AppCall=>CApplication | NormalCall=>CAbstraction
   | AtomicCall=>CVar | StepCall=>SContract end).
Fixpoint encode_fields (fs:list code) : code :=
  match fs with []=>Atom GEmpty | f::fs=>Pair f (encode_fields fs) end.
Fixpoint encode_history (h:history) : code :=
  match h with Call k fs cs => Pair (encode_kind k)
    (Pair (encode_fields fs)
      ((fix go (xs:list history) : code :=
        match xs with []=>Atom GEmpty
        | x::xs=>Pair (encode_history x) (go xs) end) cs))
  end.
Definition decode_kind c : option call_kind :=
  match c with Atom CApplication=>Some AppCall
  | Atom CAbstraction=>Some NormalCall | Atom CVar=>Some AtomicCall
  | Atom SContract=>Some StepCall | _=>None end.
Fixpoint decode_fields (c:code) : option(list code) :=
  match c with Atom GEmpty=>Some[]
  | Pair f fs=>match decode_fields fs with
               Some fields=>Some(f::fields)|None=>None end
  | _=>None end.
Fixpoint decode_history (c:code) : option history :=
  match c with Pair k (Pair fs cs)=>
    match decode_kind k,decode_fields fs,decode_children cs with
    | Some kind,Some fields,Some children=>Some(Call kind fields children)
    | _,_,_=>None end
  | _=>None end
with decode_children (c:code) : option(list history) :=
  match c with Atom GEmpty=>Some[]
  | Pair h hs=>match decode_history h,decode_children hs with
               Some x,Some xs=>Some(x::xs)|_,_=>None end
  | _=>None end.
Fixpoint history_field_count (h:history) : nat :=
  match h with Call _ fs cs => length fs +
    (fix go (xs:list history) : nat :=
      match xs with []=>0 | x::xs=>history_field_count x + go xs end) cs
  end.

Lemma kind_size k : code_size (encode_kind k)=1.
Proof. destruct k;reflexivity. Qed.
Lemma fields_size fs :
  code_size (encode_fields fs)=S(length fs + fold_right(fun c n=>code_size c+n)0 fs).
Proof. induction fs;cbn[encode_fields code_size length fold_right];lia. Qed.
Lemma fields_positive fs :
  length fs<=fold_right(fun c n=>code_size c+n)0 fs.
Proof.
 induction fs as[|c fs IH];cbn[length fold_right];[lia|].
 assert(1<=code_size c)by(destruct c;cbn[code_size];lia);lia.
Qed.

Lemma history_induction (P:history->Prop) :
  (forall k fs cs,Forall P cs->P(Call k fs cs))->forall h,P h.
Proof.
 intros step;fix IH 1;intros[k fs cs];apply step.
 induction cs as[|h cs IHcs];constructor;[apply IH|exact IHcs].
Qed.

Lemma fields_roundtrip fs : decode_fields(encode_fields fs)=Some fs.
Proof. induction fs;cbn[encode_fields decode_fields];[reflexivity|now rewrite IHfs]. Qed.
Theorem history_roundtrip h : decode_history(encode_history h)=Some h.
Proof.
 revert h;apply history_induction;intros k fs cs H.
 cbn[encode_history decode_history].
 rewrite fields_roundtrip.
 assert(C:decode_children
   ((fix go(xs:list history):code:=match xs with []=>Atom GEmpty
      |x::xs=>Pair(encode_history x)(go xs)end)cs)=Some cs).
 { induction H as[|h cs HH HC IH];cbn[decode_children];[reflexivity|].
   now rewrite HH,IH. }
 rewrite C;destruct k;reflexivity.
Qed.
Corollary history_encoding_injective h h' :
  encode_history h=encode_history h'->h=h'.
Proof.
 intro H;apply(f_equal decode_history)in H;rewrite !history_roundtrip in H;now inversion H.
Qed.

Theorem history_encoding_exact h :
  S(code_size(encode_history h))=
  6*history_calls h+history_field_count h+history_volume h.
Proof.
 revert h;apply history_induction;intros k fs cs H.
 cbn[encode_history code_size history_calls history_field_count history_volume].
 rewrite kind_size,fields_size.
 induction H as[|h cs HH HC IH];cbn[code_size];lia.
Qed.

Theorem history_fields_bound h : history_field_count h<=history_volume h.
Proof.
 revert h;apply history_induction;intros k fs cs H.
 cbn[history_field_count history_volume].
 pose proof(fields_positive fs).
 induction H as[|h cs HH HC IH];cbn;lia.
Qed.

Theorem history_code_bound h :
  code_size(encode_history h)<6*history_calls h+2*history_volume h.
Proof.
 pose proof(history_encoding_exact h);pose proof(history_fields_bound h);lia.
Qed.

Theorem history_peak_bound h : history_peak h<=history_volume h.
Proof.
 revert h;apply history_induction;intros k fs cs H.
 cbn[history_peak history_volume].
 apply Nat.max_lub;[lia|].
 induction H as[|h cs HH HC IH];cbn;[lia|].
 apply Nat.max_lub;lia.
Qed.

Corollary run_history_code_bound A (r:run A) :
  code_size(encode_history(execution r))<6*main_calls r+2*field_volume r.
Proof. apply history_code_bound. Qed.

End PositiveNormalizationExecutionTrace.
Print Assumptions PositiveNormalizationExecutionTrace.history_encoding_exact.
Print Assumptions PositiveNormalizationExecutionTrace.history_roundtrip.
Print Assumptions PositiveNormalizationExecutionTrace.history_encoding_injective.
Print Assumptions PositiveNormalizationExecutionTrace.history_code_bound.
Print Assumptions PositiveNormalizationExecutionTrace.history_peak_bound.
Print Assumptions PositiveNormalizationExecutionTrace.run_history_code_bound.
