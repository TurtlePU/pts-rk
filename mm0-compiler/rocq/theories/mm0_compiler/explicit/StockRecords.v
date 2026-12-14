From Stdlib Require Import List PeanoNat Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMInput CompactRecords.
From PTSrk.ExplicitPTS Require CompactRefinement TheoremFile.
From PTSrk.MM0Compiler.Explicit Require StockRelease.
Import ListNotations.

(** All four emitted proof shapes use only these three arities. *)
Inductive shaped : kind->node->Prop :=
| atom k t : layout t=(k,[]) -> shaped k (leaf t)
| two k t i j a b : layout t=(k,[i;j]) -> shaped i a -> shaped j b -> shaped k (binary t a b)
| three k t i j l a b c : layout t=(k,[i;j;l]) -> shaped i a -> shaped j b -> shaped l c -> shaped k (ternary t a b c).
Fixpoint encode x pos rest :=
  let cell t:=Cell (Some t) (pos+nodes x) in match x with
  | leaf t=>cell t::rest
  | binary t a b=>cell t::encode a (S pos) (encode b (S pos+nodes a) rest)
  | ternary t a b c=>cell t::encode a (S pos) (encode b (S pos+nodes a) (encode c (S pos+nodes a+nodes b) rest))
  | _=>rest end.
Lemma tags k x : shaped k x -> forall pos rest,map code (encode x pos rest)=spell x (map code rest).
Proof. induction 1;intros;cbn [encode map spell];rewrite ?IHshaped1,?IHshaped2,?IHshaped3;reflexivity. Qed.
Lemma frames k x : shaped k x -> forall pos rest,parses k pos (encode x pos rest) (pos+nodes x) rest.
Proof.
  induction 1;intros; cbn [encode];apply parse_node;[now rewrite H| |now rewrite H| |now rewrite H|];
    rewrite H;cbn [snd].
  - replace (pos+nodes (leaf t)) with (S pos) by (cbn;lia); constructor.
  - eapply parse_cons;[apply IHshaped1|]. eapply parse_cons;[apply IHshaped2|].
    replace (pos+nodes (binary t a b)) with (S pos+nodes a+nodes b) by (cbn;lia);constructor.
  - eapply parse_cons;[apply IHshaped1|]. eapply parse_cons;[apply IHshaped2|].
    eapply parse_cons;[apply IHshaped3|].
    replace (pos+nodes (ternary t a b c)) with (S pos+nodes a+nodes b+nodes c) by (cbn;lia);constructor.
Qed.
Lemma emitted_shape {g} (F:TheoremFile.file g) m es : StockRelease.written F m es ->
  shaped library (library_node (CompactRefinement.encode_file F)).
Proof. induction 1;cbn; repeat first [assumption|eapply atom;reflexivity|eapply two;[reflexivity| |]|eapply three;[reflexivity| | |]].
Qed.
Definition records {g} (F:TheoremFile.file g) := encode (library_node (CompactRefinement.encode_file F)) 0 [].
Theorem complete {g} (F:TheoremFile.file g) m es : StockRelease.written F m es ->
  represents (records F) (CompactRefinement.encode_file F).
Proof. intro W;pose proof (emitted_shape _ _ _ W) as S;split;[eexists;apply frames,S|exact (tags _ _ S 0 [])]. Qed.
Print Assumptions complete.
