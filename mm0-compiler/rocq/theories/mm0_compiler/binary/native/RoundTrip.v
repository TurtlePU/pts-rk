From Stdlib Require Import Lists.List NArith.NArith micromega.Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0NativeSyntax.
From PTSrk.MM0Compiler.Reader Require Ground.
From PTSrk.MM0Compiler.Forward Require Search.
From PTSrk.MM0Compiler.Binary Require NativeWire Statement File Program Checked Emit.
From PTSrk.MM0Compiler.NativeBinary Require FromTyping.
Import ListNotations MM0FiniteSignature MM0NativeSyntax.
Local Open Scope N_scope.

Lemma unary_length i : length (Statement.heads (quote_nat i))=S i.
Proof. induction i; cbn; auto. Qed.

(** Quoting a rank or index costs one successor per unit. The MM0 file bound
    therefore puts every quoted Nat inside the native 63-bit range. *)
Lemma small_fits n : n < 4294967296 -> NativeWire.fits_nat n = true.
Proof. intro H. unfold NativeWire.fits_nat. rewrite N.div_small by lia. reflexivity. Qed.
Lemma index_room n (t:Term nat n) :
  N.of_nat (length (Statement.heads (quote_term t))) < 4294967296 -> NativeWire.fits t=true.
Proof.
  induction t; cbn [quote_term Statement.heads NativeWire.fits]; intro H; auto.
  all: try solve [apply small_fits; cbn [length] in H; rewrite unary_length in H; lia].
  all: apply Bool.andb_true_iff; cbn [length] in H; rewrite length_app in H;
    split; [apply IHt1|apply IHt2]; lia.
Qed.
Lemma heads_fit ids : (length ids <= length (Statement.instructions ids))%nat.
Proof. induction ids; cbn; lia. Qed.
Lemma pair_room m a body : File.size (Statement.write m a) body<=File.limit ->
  NativeWire.fits m=true /\ NativeWire.fits a=true.
Proof.
  unfold File.size,File.limit,Statement.write.
  set (xs:=Statement.heads (quote_term m)); set (ys:=Statement.heads (quote_term a)).
  intro H; pose proof (heads_fit (35::xs++ys)) as L; cbn [length] in L.
  rewrite length_app in L. split; apply index_room; fold xs ys; lia.
Qed.

Definition read pin file := match Checked.read pin file with
| Some (m,a) => NativeWire.encode m a | None=>None end.
Definition export m a (d:@typ nat RankSorts 0 ε m a) :=
  Emit.compile (projT1 (FromTyping.instructions m a d)).

Lemma without_pin pin file result : Checked.read pin file=Some result ->
  Checked.read None file=Some result.
Proof.
  unfold Checked.read. destruct (Checked.inspect file) as [c|]; [|discriminate].
  unfold Ground.read. destruct (list_eq_dec _ _ _); [|discriminate].
  destruct (Ground.replay _ _) as [goal|]; [|discriminate].
  destruct (Ground.atom_eq _ _); [|discriminate].
  destruct (Ground.requested pin goal); [auto|discriminate].
Qed.

Theorem exact m a (d:@typ nat RankSorts 0 ε m a) :
  let ops:=FromTyping.code m a d in forallb Program.valid ops=true ->
  File.size (Statement.write m a) (Program.write ops)<=File.limit ->
  { file | exists order,
    export m a d=Some(order,file) /\
    read None file=Some (NativeWire.pair m a) /\
    read (Some (Search.at_judgment m a)) file=Some (NativeWire.pair m a) /\
    NativeWire.decode (NativeWire.pair m a)=Some(m,a) }.
Proof.
  intros ops V S. destruct (FromTyping.certified m a d V S) as [file F]. exists file. destruct F as [order [q [E [_ [_ [R _]]]]]].
  exists order; split; [exact E|].
  destruct (pair_room _ _ _ S) as [M A]. pose proof (without_pin _ _ _ R) as U.
  split; [unfold read,NativeWire.encode; now rewrite U,M,A|].
  split; [unfold read,NativeWire.encode; now rewrite R,M,A|now apply NativeWire.decode_pair].
Defined.
Print Assumptions exact.

(** Soundness also covers externally produced files accepted by this reader. *)
Theorem read_typed pin file wire : read pin file = Some wire ->
  exists m a, NativeWire.decode wire = Some (m,a) /\
    wire = NativeWire.pair m a /\ @typ nat RankSorts 0 ε m a /\
    (forall q, pin = Some q -> q = Search.at_judgment m a).
Proof.
  unfold read. destruct (Checked.read pin file) as [[m a]|] eqn:C; [|discriminate].
  unfold NativeWire.encode. destruct (NativeWire.fits m && NativeWire.fits a)%bool eqn:B;
    [|discriminate]. intros [= <-]. apply Bool.andb_true_iff in B as [M A].
  destruct (Checked.sound _ _ _ _ C) as [ops [cert [_ [_ [_ [_ [pins typed]]]]]]].
  exists m,a. repeat split; auto using NativeWire.decode_pair.
Qed.
Print Assumptions read_typed.
