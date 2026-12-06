(** Search directly for an original annotated typing derivation. A successful
    packet supplies the axiom stage as well as a certificate at that stage.
    Every inhabitant, including one obtained without Hilbert replay, is covered. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Logic.ConstructiveEpsilon.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks.
From PTSrk.SelfConsistency Require Import NativeProofCodes CertificateAdequacy StructuralCodes
 CertificateSerialization ProofBinaryCodec.
From Hw Require Import Theories Hilbert EAInterpretation FullNATInterpretation ProofCode.
From CutTransfer Require Transfer.
From EqualityPatterns Require Stages.
From Pi1Reflection Require StandardPart.
Unset Implicit Arguments.
Module C := NativeProofCodes.NativeProofCodes.
Module Binary := ProofBinaryCodec.ProofBinaryCodec.

Definition unpack w : option(nat*C.Certificate 0) :=
 match Binary.decode w with
 | Some(Pair stage tree) =>
   match decode_nat stage, decode_certificate tree 0 with
   | Some b,Some q=>Some(b,q) | _,_=>None end
 | _=>None end.
Definition pack b (q:C.Certificate 0) := Binary.encode(Pair(encode_nat b)(encode_certificate q)).
Lemma roundtrip b q : unpack(pack b q)=Some(b,q).
Proof. unfold unpack,pack;rewrite Binary.roundtrip,nat_roundtrip,certificate_roundtrip;reflexivity. Qed.

Definition accepts p w :=
 match unpack w with
 | Some(b,q)=>C.check ε q && C.term_eqb(C.type q)(Transfer.diagram_type b p)
 | None=>false
 end.
Definition available p := exists w,accepts p w=true.

Lemma complete p b (h:Transfer.closed_at(Transfer.diagram_type b p)):available p.
Proof.
 destruct h as [t typed]. destruct(@certificate_complete 0 ε t _ typed)as [q [ok [_ shape]]].
 exists(pack b q);unfold accepts;rewrite roundtrip,ok;cbn [andb].
 apply C.term_eqb_correct;exact shape.
Qed.
Definition read p w (yes:accepts p w=true) : Transfer.family p.
Proof.
 unfold accepts in yes;destruct(unpack w) as [[b q]|] eqn:decoded;[|discriminate].
 apply andb_true_iff in yes as [accepted classifier].
 apply C.term_eqb_correct in classifier;apply(@Stages.eventually p b).
 exists(C.subject q);rewrite <-classifier;exact(certificate_sound q ε accepted).
Defined.
Definition run p (terminates:available p) : Transfer.family p :=
 let code:=constructive_indefinite_ground_description_nat
   (fun w=>accepts p w=true)(fun w=>Bool.bool_dec _ _) terminates in
 read p(proj1_sig code)(proj2_sig code).
Theorem exact_family p : inhabited(Transfer.family p) <-> available p.
Proof.
 split;[intros [[b tail]];apply(complete p b (tail b (Nat.le_refl b)))|intro h;constructor;apply run,h].
Qed.

Definition positive phi := available(full_nat_translation 0 phi).
Definition produces := forall phi,pi1_pred_sentenceb phi=true->Provable TEA(StandardPart.flat phi)->
 Transfer.family(full_nat_translation 0 phi).
Definition includes := forall phi,pi1_pred_sentenceb phi=true->forall source,
 check_code_for TEA(StandardPart.flat phi)source=true ->positive phi.

Theorem forward_inclusion : inhabited produces <-> includes.
Proof.
 split.
 - intros [f] phi ok c source;apply(proj1(exact_family _));constructor.
   apply f;[exact ok|exact(@code_checker_sound TEA _ c source)].
 - intros all;constructor;intros phi ok source;apply run.
   destruct(@code_checker_complete TEA _ source)as [c found];apply(all phi ok c found).
Qed.

Definition reverse_includes := forall phi,pi1_pred_sentenceb phi=true->forall m w,
 accepts(full_nat_translation m phi)w=true->exists c,check_code_for TEA(ea_superexp_translation phi)c=true.
Theorem reverse_inclusion : reverse_includes <->
 (forall phi,pi1_pred_sentenceb phi=true->forall m b,
 Transfer.closed_at(Transfer.classifier phi m b)->Provable TEA(ea_superexp_translation phi)).
Proof.
 split.
 - intros inc phi ok m b typed. destruct(complete _ b typed)as [w yes].
   apply(proj2(code_checker_correct TEA _)),(inc phi ok m w yes).
 - intros reflect phi ok m w yes.
   destruct(read _ w yes)as [b later];apply code_checker_complete.
   exact(reflect phi ok m b (later b (Nat.le_refl b))).
Qed.

(** Choosing from a merely double-negated success for an arbitrary stream of
    genuine packets has exactly the strength of the Boolean Markov principle.
    It does not assert this for the one fixed enumeration above. *)
Definition stream_extraction := forall p (c:nat->option nat),
 ~~(exists i w,c i=Some w /\ accepts p w=true) ->
 exists i w,c i=Some w /\ accepts p w=true.
Definition markov := forall f:nat->bool,~~(exists i,f i=true)->exists i,f i=true.
Theorem stream_boundary p (real:available p) : stream_extraction <-> markov.
Proof.
 split.
 - intros search f nn;destruct real as [w yes].
   pose(c:=fun i=>if f i then Some w else None).
   assert(event:~~(exists i u,c i=Some u /\ accepts p u=true)).
   { intros no;apply nn;intros [i fi];apply no;exists i,w;unfold c;rewrite fi;auto. }
   destruct(search p c event)as [i [u [some _]]];exists i;unfold c in some.
   destruct(f i);congruence.
 - intros mp goal c nn.
   pose(f:=fun i=>match c i with Some w=>accepts goal w|None=>false end).
   assert(event:~~(exists i,f i=true)).
   { intros no;apply nn;intros [i [w [some yes]]];apply no;exists i;unfold f;now rewrite some. }
   destruct(mp f event)as [i hit];unfold f in hit;destruct(c i)as [w|]eqn:some;[|discriminate].
   exists i,w;auto.
Qed.
Print Assumptions read.
Print Assumptions exact_family.
Print Assumptions forward_inclusion.
Print Assumptions reverse_inclusion.
Print Assumptions stream_boundary.
