From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk.ExplicitPTS Require Import NetAdd NetBits RAMPortGraph RAMPortTrace PRAMPortSignature.
From PTSrk.ExplicitPTS.research Require RadixCompactSerialVerdict RadixCompactAlphabet
  RadixRAMTreeVerdict RadixRAMTreeAlphabet.
Set Implicit Arguments.
Set Universe Polymorphism.

(** Choose the format and the fixed word-width multiplier before reading any
    input. Neither the alphabet nor the rule table depends on the stream. *)
Record machine := Machine {
  symbol : Set;
  polarity : symbol -> bool;
  arity : symbol -> nat;
  rules : symbol -> symbol -> option (graph@{Set Set Set Set} symbol nat);
  input : list bool -> graph@{Set Set Set Set} symbol unit;
  output : bool -> graph@{Set Set Set Set} symbol unit
}.
Definition tree_machine c :=
  @Machine RadixRAMTreeEndpoint.label RadixRAMTreeEndpoint.pos RadixRAMTreeEndpoint.aux
    (RadixRAMTreeEndpoint.table c) (fun bs => RadixRAMTreeVerdict.entry c bs (var tt))
    (fun z => RadixRAMTreeEndpoint.answer z (var tt)).
Definition compact_machine b :=
  @Machine (RadixCompactMachine.label b) (@RadixCompactMachine.pos b) (@RadixCompactMachine.aux b)
    (@RadixCompactMachine.table b) (@RadixCompactSerialVerdict.entry b) (@RadixCompactSerialVerdict.flag b).
Definition checker (tree : bool) b := if tree then tree_machine (S b) else compact_machine b.

Theorem finite_signature tree b : let M := checker tree b in
  (exists labels : list (symbol M), forall s, In s labels) /\
  exists bound, rules_well_formed (polarity M) (arity M) (rules M) bound.
Proof.
  destruct tree; intro M; split.
  - exists (@RadixFiniteCatalog.labels RadixRAMTreeEndpoint.label RadixRAMTreeAlphabet.inv_tree_endpoint).
    exact RadixRAMTreeAlphabet.covers_tree.
  - eexists; exact (RadixRAMTreeEndpoint.signature (S b)).
  - exists (@RadixFiniteCatalog.labels (RadixCompactMachine.label b) (RadixCompactAlphabet.compact b)).
    exact (@RadixCompactAlphabet.covers_compact b).
  - eexists; exact (@RadixCompactMachine.signature b).
Qed.

(** At the terminal configuration the public wire is connected to one positive
    nullary agent.  The two answers have distinct labels. *)
Theorem single_output tree b : let M := checker tree b in
  exists mark : bool -> symbol M,
    (forall z, output M z = equation (node (mark z) nil) (var tt) /\
               polarity M (mark z) = true /\ arity M (mark z) = 0) /\
    mark true <> mark false.
Proof.
  destruct tree; intro M.
  - exists RadixRAMTreeEndpoint.Answer; split.
    + intros []; repeat split; reflexivity.
    + discriminate.
  - exists (fun z => @RadixCompactMachine.back b
      (@RadixCompactRelease.final b (@RadixFinalPorts.native b
        (RadixLevelHost.Verdict (RadixVerdictPorts.Answer z))))); split.
    + intros []; repeat split; reflexivity.
    + discriminate.
Qed.

Definition certificate (tree : bool) c bs :=
  exists ws, concat ws = bs /\
    Forall (fun x : list bool => length x = NetBits.width c (length ws)) ws /\
    RadixSerial.accepts_words tree (map number ws).
Definition trace (M : machine) bs d v z :=
  RAMPortTrace.path (polarity M) (rules M) (input M bs) d v (output M z).

(** The tree branch proves the stronger linear work bound. The compact branch
    includes all work from the first input bit through the sole Boolean. *)
Theorem serial_verification tree b : 2 <= S b ->
  exists C, forall bs, let n := length bs in
  exists answer rounds work,
    trace (checker tree b) bs rounds work answer /\
    (answer = true <-> certificate tree (S b) bs) /\
    rounds <= C * (n + 2) /\
    work <= (if tree then C * (n + 2) else C * (n + 2) * Nat.log2_up (n + 2)).
Proof.
  intros Margin; destruct tree.
  - exists (RadixRAMTreeVerdict.rate (S b)); intros bs n.
    destruct (@RadixRAMTreeVerdict.raw unit (S b) bs (var tt) Margin) as [d [Run Cost]].
    exists (RadixSerial.decide true (S b) bs), d, d.
    split; [apply RadixBackendWire.physical, Run |].
    split; [apply RadixSerial.serial_decision, Margin | exact (conj Cost Cost)].
  - destruct (@RadixCompactSerialVerdict.raw b Margin) as [C Checks].
    exists C; intros bs n; destruct (Checks bs) as [d [v [Run Bounds]]].
    exists (RadixSerial.decide false (S b) bs), d, v.
    split; [exact Run |].
    split; [apply RadixSerial.serial_decision, Margin | exact Bounds].
Qed.
Print Assumptions finite_signature.
Print Assumptions single_output.
Print Assumptions serial_verification.
