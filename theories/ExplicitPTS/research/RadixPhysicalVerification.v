From Stdlib Require Import Arith.PeanoNat Lists.List.
From PTSrk.ExplicitPTS Require Import NetAdd NetBits RAMPortGraph RAMPortTrace PRAMPortSignature
  RAMPortInjection PRAMFiniteAlphabet.
From PTSrk.ExplicitPTS.research Require RadixFiniteCatalog RadixMinimize RadixQuotient.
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
Definition source_checker (tree : bool) b := if tree then tree_machine (S b) else compact_machine b.

Theorem source_finite_signature tree b : let M := source_checker tree b in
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
Theorem source_single_output tree b : let M := source_checker tree b in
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
Theorem source_serial_verification tree b : 2 <= S b ->
  exists C, forall bs, let n := length bs in
  exists answer rounds work,
    trace (source_checker tree b) bs rounds work answer /\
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

(** Keep the interface distinct. Both input encodings use an end marker,
    a digit of either value and a fixed controller. The two probes contain
    all of them. No certificate is used to build the partition. *)
Definition public (M : machine) :=
  graph_symbols (input M nil) ++ graph_symbols (input M (false :: true :: nil)) ++
  graph_symbols (output M true) ++ graph_symbols (output M false).

(** Bundle the catalog with the checker so extraction can share one
    partition between the rule function, the endpoints and enumeration. *)
Record compilation := Compiled { net : machine; alphabet : list (symbol net) }.
Section Compile.
Variable M : machine.
Variable A : RadixFiniteCatalog.alphabet (symbol M).
Definition symbol_eq := @RadixFiniteCatalog.compare _ A.
Local Abbreviation eqL := symbol_eq.
Local Abbreviation xs := (@RadixFiniteCatalog.labels _ A).
Local Abbreviation cover := (@RadixFiniteCatalog.listed _ A).
Local Abbreviation pol := (polarity M).
Local Abbreviation ar := (arity M).
Local Abbreviation T := (rules M).
Definition build (f : symbol M -> symbol M) (I : forall x, f (f x) = f x) :=
  let encode := @RadixQuotient.encode _ f I in
  @Compiled
    (@Machine (RadixQuotient.state f)
      (@RadixQuotient.positive _ f pol) (@RadixQuotient.degree _ f ar)
      (@RadixQuotient.table _ f I T)
      (fun bs => place encode (input M bs))
      (fun z => place encode (output M z)))
    (@RadixQuotient.catalog _ eqL f I xs).

Definition representative := RadixMinimize.minimize eqL xs pol ar T (public M).
Lemma fixed x : representative (representative x) = representative x.
Proof. apply RadixMinimize.idem, cover. Qed.
Definition compile := @build representative fixed.
Local Abbreviation code := (@RadixQuotient.encode _ representative fixed).
Lemma listed s : In s (alphabet compile).
Proof. apply RadixQuotient.complete, cover. Qed.
Lemma finite B : rules_well_formed pol ar T B ->
  let N := net compile in rules_well_formed (polarity N) (arity N) (rules N) B.
Proof.
  intro W; exact (@RadixQuotient.signature _ eqL representative fixed pol ar T
    (RadixMinimize.polar eqL xs pol ar T (public M))
    (RadixMinimize.arity eqL xs pol ar T (public M)) B W).
Qed.

(** Every valid identification of source labels also holds in this
    compilation. The ordering of the catalog only chooses representatives. *)
Theorem coarsest (q : symbol M -> symbol M) :
  (forall x, q (q x) = q x) ->
  (forall x, RadixMinimize.observe eqL pol ar (public M) (q x) =
             RadixMinimize.observe eqL pol ar (public M) x) ->
  RadixMinimize.respects T q ->
  forall x, representative (q x) = representative x.
Proof. apply RadixMinimize.coarsest, cover. Qed.

Lemma preserve B bs d w z : rules_well_formed pol ar T B ->
  trace M bs d w z -> trace (net compile) bs d w z.
Proof.
  intros W Run; exact (@RadixQuotient.path _ eqL representative fixed pol T
    (RadixMinimize.polar eqL xs pol ar T (public M))
    (@RadixMinimize.uniform _ eqL xs cover pol ar T (public M) B W)
    _ _ _ _ _ Run).
Qed.

Definition terminal (N : machine) :=
  exists mark : bool -> symbol N,
    (forall z, output N z = equation (node (mark z) nil) (var tt) /\
               polarity N (mark z) = true /\ arity N (mark z) = 0) /\
    mark true <> mark false.
Lemma answers : terminal M -> terminal (net compile).
Proof.
  intros [mark [H D]].
  assert (K : forall z, representative (mark z) = mark z).
  { intro z; apply RadixMinimize.pinned.
    unfold public; apply in_or_app; right; apply in_or_app; right.
    apply in_or_app; destruct z; [left|right]; rewrite (proj1 (H _)); now left. }
  exists (fun z => code (mark z)); split.
  - intro z; destruct (H z) as [G [P Z]].
    change (place code (output M z) = equation (node (code (mark z)) nil) (var tt) /\
            pol (representative (mark z)) = true /\ ar (representative (mark z)) = 0).
    rewrite G, K; auto.
  - intro E; apply D; rewrite <- (K true), <- (K false).
    exact (f_equal (@RadixQuotient.decode _ representative) E).
Qed.
End Compile.

Definition catalog (tree : bool) b :
  RadixFiniteCatalog.alphabet (symbol (source_checker tree b)).
Proof.
  destruct tree; [exact RadixRAMTreeAlphabet.inv_tree_endpoint|exact (RadixCompactAlphabet.compact b)].
Defined.
Definition compiled tree b := @compile (source_checker tree b) (catalog tree b).
Definition checker tree b := net (compiled tree b).
Definition checker_labels tree b := alphabet (compiled tree b).

Theorem finite_signature tree b : let M := checker tree b in
  (exists labels : list (symbol M), forall s, In s labels) /\
  exists bound, rules_well_formed (polarity M) (arity M) (rules M) bound.
Proof.
  split.
  - exists (checker_labels tree b); apply listed.
  - destruct (source_finite_signature tree b) as [_ [B W]].
    exists B; apply finite, W.
Qed.

Theorem single_output tree b : terminal (checker tree b).
Proof. apply answers, source_single_output. Qed.

Theorem same_trace tree b bs d w z :
  trace (source_checker tree b) bs d w z -> trace (checker tree b) bs d w z.
Proof.
  destruct (source_finite_signature tree b) as [_ [B W]].
  exact (@preserve _ (catalog tree b) B bs d w z W).
Qed.

Theorem serial_verification tree b : 2 <= S b ->
  exists C, forall bs, let n := length bs in
  exists answer rounds work,
    trace (checker tree b) bs rounds work answer /\
    (answer = true <-> certificate tree (S b) bs) /\
    rounds <= C * (n + 2) /\
    work <= (if tree then C * (n + 2) else C * (n + 2) * Nat.log2_up (n + 2)).
Proof.
  intro Margin; destruct (@source_serial_verification tree b Margin) as [C H].
  exists C; intros bs; destruct (H bs) as [z [d [w [Run Bounds]]]].
  exists z, d, w; split; [now apply same_trace|exact Bounds].
Qed.
Print Assumptions coarsest.
Print Assumptions finite_signature.
Print Assumptions single_output.
Print Assumptions same_trace.
Print Assumptions serial_verification.
