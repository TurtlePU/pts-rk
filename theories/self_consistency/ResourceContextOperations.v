(** Independent literal operation graphs for ordered resource occurrences.
    Resource-type fields are arbitrary codes: a rejected candidate analysis
    still has context data. Canonical binary indices are checked separately.
    No graph constructor assumes a computed result or an acceptance theorem. *)
From Stdlib Require Import Lists.List NArith.NArith NArith.Nnat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping BinaryRealization.
Import ListNotations.

Module ResourceContextOperations.
Module R := ResourceTyping.ResourceTyping.
Definition nil_code := R.rnil.
Definition occurrence i A := Pair i A.
Definition cons_code i A G := R.rcons(occurrence i A)G.
Fixpoint encode_context(G:R.context):code :=
  match G with []=>nil_code|(i,A)::G=>cons_code(encode_nat i)A(encode_context G)end.
Fixpoint decode_context(g:code):option R.context :=
  match g with
  | Atom GEmpty=>Some[]
  | Pair(Atom GExtend)(Pair(Pair i A)G)=>
    match decode_nat i,decode_context G with Some n,Some D=>Some((n,A)::D)|_,_=>None end
  | _=>None end.
Theorem context_roundtrip G : decode_context(encode_context G)=Some G.
Proof. induction G as[|[i A]G IH];cbn[encode_context nil_code cons_code occurrence R.rnil R.rcons decode_context];
  [reflexivity|now rewrite nat_roundtrip,IH]. Qed.
Theorem context_decode_encode g G : decode_context g=Some G->encode_context G=g.
Proof.
  revert g G;fix IH 1;intros g G H.
  destruct g as[t|h fields].
  - destruct t;try discriminate;inversion H;reflexivity.
  - destruct h as[t|a b];[destruct t;try discriminate|discriminate].
    destruct fields as[t|entry tail];[discriminate|].
    destruct entry as[t|i A];[discriminate|].
    cbn[decode_context]in H.
    destruct(decode_nat i)as[n|]eqn:Hi;[|discriminate].
    destruct(decode_context tail)as[D|]eqn:HD;[|discriminate].
    inversion H;subst G;cbn[encode_context cons_code occurrence R.rcons].
    now rewrite(nat_decode_encode _ _ Hi),(IH tail D HD).
Qed.
Theorem encode_context_injective G D : encode_context G=encode_context D->G=D.
Proof. intro H;pose proof(context_roundtrip G)as E;rewrite H,context_roundtrip in E;congruence. Qed.

(** Reuse the previously checked independent binary grammar/carry graph. *)
Module Binary := BinaryRealization.BinaryRealization.
Definition Positive := Binary.positive_code.
Definition Successor := Binary.successor_code.
Inductive Natural : code->Prop :=
| natural_zero : Natural(Atom NZero)
| natural_positive p : Positive p->Natural p.
Theorem positive_coverage p : Positive(encode_positive p).
Proof. apply Binary.encoded_positive. Qed.
Theorem positive_reconstruction c : Positive c->exists p,c=encode_positive p.
Proof. apply Binary.positive_code_exact. Qed.
Lemma positive_as_nat p : encode_nat(Pos.to_nat p)=encode_positive p.
Proof. change(encode_nat(N.to_nat(Npos p))=encode_positive p);unfold encode_nat;now rewrite N2Nat.id. Qed.
Theorem natural_coverage n : Natural(encode_nat n).
Proof. unfold encode_nat;destruct(N.of_nat n);[constructor|constructor;apply positive_coverage]. Qed.
Theorem natural_reconstruction c : Natural c->exists n,c=encode_nat n.
Proof. intros H;destruct H.
  - exists 0;reflexivity.
  - destruct(positive_reconstruction _ H)as[q ->];exists(Pos.to_nat q);symmetry;apply positive_as_nat.
Qed.
Theorem natural_exact c : Natural c <-> exists n,decode_nat c=Some n.
Proof. split.
  - intro H;destruct(natural_reconstruction _ H)as[n ->];exists n;apply nat_roundtrip.
  - intros[n H];rewrite <-(nat_decode_encode _ _ H);apply natural_coverage.
Qed.
Theorem successor_coverage n : Successor(encode_nat n)(encode_nat(S n)).
Proof. apply Binary.encoded_natural_successor. Qed.
Theorem successor_reconstruction c d : Successor c d->exists n,c=encode_nat n /\ d=encode_nat(S n).
Proof. apply Binary.successor_code_natural_exact. Qed.

Inductive ContextForm : code->Prop :=
| context_nil : ContextForm nil_code
| context_cons i A G : Natural i->ContextForm G->ContextForm(cons_code i A G).
Inductive Append : code->code->code->Prop :=
| append_nil D : ContextForm D->Append nil_code D D
| append_cons i A G D E : Natural i->Append G D E->Append(cons_code i A G)D(cons_code i A E).
Inductive Bound : code->code->Prop :=
| bound_nil : Bound nil_code R.rnil
| bound_zero A G As : Bound G As->Bound(cons_code(Atom NZero)A G)(R.rcons A As)
| bound_positive i A G As : Positive i->Bound G As->Bound(cons_code i A G)As.
Inductive Outer : code->code->Prop :=
| outer_nil : Outer nil_code nil_code
| outer_zero A G D : Outer G D->Outer(cons_code(Atom NZero)A G)D
| outer_successor i j A G D : Successor j i->Outer G D->Outer(cons_code i A G)(cons_code j A D).

Theorem context_coverage G : ContextForm(encode_context G).
Proof. induction G as[|[i A]G IH];cbn;constructor;auto using natural_coverage. Qed.
Theorem context_reconstruction g : ContextForm g->exists G,g=encode_context G.
Proof. intro H;induction H.
  - exists[];reflexivity.
  - destruct(natural_reconstruction _ H)as[n ->];destruct IHContextForm as[D ->];exists((n,A)::D);reflexivity.
Qed.
Theorem context_exact g : ContextForm g <-> exists G,decode_context g=Some G.
Proof. split.
  - intro H;destruct(context_reconstruction _ H)as[G ->];exists G;apply context_roundtrip.
  - intros[G H];rewrite <-(context_decode_encode _ _ H);apply context_coverage.
Qed.
Theorem append_coverage G D : Append(encode_context G)(encode_context D)(encode_context(G++D)).
Proof. induction G as[|[i A]G IH];cbn;constructor;auto using context_coverage,natural_coverage. Qed.
Theorem append_reconstruction g d e : Append g d e ->
  exists G D,g=encode_context G /\ d=encode_context D /\ e=encode_context(G++D).
Proof. intro H;induction H.
  - destruct(context_reconstruction _ H)as[Ds ->];exists[],Ds;repeat split;reflexivity.
  - destruct(natural_reconstruction _ H)as[n ->];destruct IHAppend as[X[Y[->[-> ->]]]].
    exists((n,A)::X),Y;repeat split;reflexivity.
Qed.
Theorem bound_coverage G : Bound(encode_context G)(R.bound G).
Proof.
  induction G as[|[i A]G IH];[constructor|].
  destruct i as[|i];cbn[encode_context R.bound];[constructor;exact IH|].
  apply bound_positive;[|exact IH].
  unfold encode_nat;destruct(N.of_nat(S i))as[|p]eqn:E;[|apply positive_coverage].
  pose proof(Nat2N.id(S i));rewrite E in H;discriminate.
Qed.
Theorem bound_reconstruction g a : Bound g a ->exists G,g=encode_context G /\ a=R.bound G.
Proof. intro H;induction H.
  - exists[];split;reflexivity.
  - destruct IHBound as[D[-> ->]];exists((0,A)::D);split;reflexivity.
  - destruct(positive_reconstruction _ H)as[p ->];destruct IHBound as[D[-> ->]].
    exists((Pos.to_nat p,A)::D);cbn[encode_context];rewrite positive_as_nat;split;[reflexivity|].
    cbn[R.bound];destruct(Pos.to_nat p)eqn:E;[|reflexivity].
    exfalso;apply(positive_has_nonzero_code p);pose proof(positive_as_nat p)as K;rewrite E in K;symmetry;exact K.
Qed.
Theorem outer_coverage G : Outer(encode_context G)(encode_context(R.outer G)).
Proof. induction G as[|[i A]G IH];[constructor|];destruct i;cbn[encode_context R.outer].
  - constructor;exact IH.
  - constructor;auto using successor_coverage.
Qed.
Theorem outer_reconstruction g d : Outer g d ->exists G,g=encode_context G /\ d=encode_context(R.outer G).
Proof. intro H;induction H.
  - exists[];split;reflexivity.
  - destruct IHOuter as[Ds[-> ->]];exists((0,A)::Ds);split;reflexivity.
  - destruct(successor_reconstruction _ _ H)as[n[-> ->]];destruct IHOuter as[Ds[-> ->]].
    exists((S n,A)::Ds);split;reflexivity.
Qed.

Theorem append_exact G D e : Append(encode_context G)(encode_context D)e <-> e=encode_context(G++D).
Proof. split.
  - intro H;destruct(append_reconstruction _ _ _ H)as[X[Y[HX[HY He]]]].
    apply encode_context_injective in HX,HY;subst X;subst Y;exact He.
  - intros->;apply append_coverage.
Qed.
Theorem bound_exact G a : Bound(encode_context G)a <-> a=R.bound G.
Proof. split.
  - intro H;destruct(bound_reconstruction _ _ H)as[D[HD Ha]].
    apply encode_context_injective in HD;subst D;exact Ha.
  - intros->;apply bound_coverage.
Qed.
Theorem outer_exact G d : Outer(encode_context G)d <-> d=encode_context(R.outer G).
Proof. split.
  - intro H;destruct(outer_reconstruction _ _ H)as[D[HD Hd]].
    apply encode_context_injective in HD;subst D;exact Hd.
  - intros->;apply outer_coverage.
Qed.
Definition raw_append g d :=
  match decode_context g,decode_context d with
  | Some G,Some D=>Some(encode_context(G++D))|_,_=>None end.
Definition raw_bound g := match decode_context g with Some G=>Some(R.bound G)|None=>None end.
Definition raw_outer g := match decode_context g with Some G=>Some(encode_context(R.outer G))|None=>None end.
Theorem raw_append_exact g d e : raw_append g d=Some e <-> Append g d e.
Proof. split.
  - unfold raw_append;destruct(decode_context g)as[G|]eqn:HG;[|discriminate].
    destruct(decode_context d)as[D|]eqn:HD;[|discriminate].
    intro H;inversion H;rewrite <-(context_decode_encode _ _ HG),<-(context_decode_encode _ _ HD);apply append_coverage.
  - intro H;destruct(append_reconstruction _ _ _ H)as[G[D[->[-> ->]]]].
    unfold raw_append;now rewrite !context_roundtrip.
Qed.
Theorem raw_bound_exact g a : raw_bound g=Some a <-> Bound g a.
Proof. split.
  - unfold raw_bound;destruct(decode_context g)as[G|]eqn:HG;[|discriminate].
    intro H;inversion H;rewrite <-(context_decode_encode _ _ HG);apply bound_coverage.
  - intro H;destruct(bound_reconstruction _ _ H)as[G[-> ->]].
    unfold raw_bound;now rewrite context_roundtrip.
Qed.
Theorem raw_outer_exact g d : raw_outer g=Some d <-> Outer g d.
Proof. split.
  - unfold raw_outer;destruct(decode_context g)as[G|]eqn:HG;[|discriminate].
    intro H;inversion H;rewrite <-(context_decode_encode _ _ HG);apply outer_coverage.
  - intro H;destruct(outer_reconstruction _ _ H)as[G[-> ->]].
    unfold raw_outer;now rewrite context_roundtrip.
Qed.
Theorem append_unique g d e f : Append g d e->Append g d f->e=f.
Proof. intros H K;apply raw_append_exact in H,K;congruence. Qed.
Theorem bound_unique g a b : Bound g a->Bound g b->a=b.
Proof. intros H K;apply raw_bound_exact in H,K;congruence. Qed.
Theorem outer_unique g d e : Outer g d->Outer g e->d=e.
Proof. intros H K;apply raw_outer_exact in H,K;congruence. Qed.
Theorem malformed_index_rejected A : decode_context(cons_code(Atom GEmpty)A nil_code)=None.
Proof. reflexivity. Qed.

Print Assumptions context_decode_encode.
Print Assumptions successor_reconstruction.
Print Assumptions append_reconstruction.
Print Assumptions bound_reconstruction.
Print Assumptions outer_reconstruction.
Print Assumptions append_coverage.
Print Assumptions bound_coverage.
Print Assumptions outer_coverage.
Print Assumptions raw_append_exact.
Print Assumptions raw_bound_exact.
Print Assumptions raw_outer_exact.
End ResourceContextOperations.
