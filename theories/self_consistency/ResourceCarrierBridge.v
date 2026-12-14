(** Rank-correct bridge from C1's U1 fold to the old C's U0 fold.
    Open the OLD output algebra first. U0 -> X has exact sort U1 and
    U0:U0 removes the padding. No fold into the whole old carrier, no
    cumulativity, and no arbitrary-inhabitant inverse or eta law is used. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks DefEq AbstractRewriting.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel
  DirectRCheck DirectRStructural DirectREval.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier
  BranchingCarrier LowValidityRankPilot.
Import ListNotations.
Module ResourceCarrierBridge.
Import CommonCodes Core Structural.
Module Old := InternalCarrier.InternalCarrier.
Module BC := BranchingCarrier.BranchingCarrier.
Module L := LowValidityRankPilot.LowValidityRankPilot.
Definition padded := nArrow(NSort 0)(NVar 90).
Definition padded_atom t := NLam 95(NSort 0)(NVar(100+Old.tag_number t)).
Definition padded_pair := nlams[(92,padded);(93,padded);(95,NSort 0)]
 (napps(NVar 91)[NApp(NVar 92)(NVar 95);NApp(NVar 93)(NVar 95)]).
Definition down := close(nlams([(0,BC.C)]++Old.fields)
 (NApp(napps(NVar 0)([padded]++map padded_atom Old.tags++[padded_pair]))(NSort 0)))eq_refl.
Definition down_type := Arrow BC.carrier Old.carrier.
Definition Down x := NApp(NClosed down)x.
Theorem down_type_sorted : Typed ε down_type(𝓤 4).
Proof. RkCheck.certify_with 512. Qed.
Theorem down_typed : Typed ε down down_type.
Proof. RkCheck.certify_with 512. Qed.
Definition down_at {n}(x:Term nat n) := app(lift_closed down)x.
Lemma down_replace {m n}(f:Fin m->Term nat n)x :
 replace f(down_at x)=down_at(replace f x).
Proof. unfold down_at;cbn[replace];rewrite replace_lift_closed;reflexivity. Qed.
Theorem down_atom_beta t : down_at(BC.atom t)=ᵝ Old.atom t.
Proof. destruct t;apply(RkEval.convert_equal_sound 512);vm_compute;reflexivity. Qed.
Lemma down_pair_schema :
 down_at(BC.PairTerm(@var nat 2(fsucc fzero))(var fzero))=ᵝ
 Old.PairTerm(down_at(var(fsucc fzero)))(down_at(var fzero)).
Proof. apply(RkEval.convert_equal_sound 1024);vm_compute;reflexivity. Qed.
Theorem down_pair_beta {n}(x y:Term nat n) :
 down_at(BC.PairTerm x y)=ᵝ Old.PairTerm(down_at x)(down_at y).
Proof.
 pose proof(replace_equiv(fin_match y(fin_match x(fun i:Fin 0=>match i with end)))
  _ _ down_pair_schema)as H.
 unfold down_at,BC.PairTerm,Old.PairTerm in *;structural_substitution_in H;exact H.
Qed.
Theorem down_quote_beta c : down_at(BC.quote c)=ᵝ Old.quote c.
Proof.
 induction c as[t|x IHx y IHy];cbn[BC.quote Old.quote].
 - apply down_atom_beta.
 - eapply beta_trans;[apply down_pair_beta|].
   unfold Old.PairTerm;apply beta_app;[apply beta_app;[reflexivity|exact IHx]|exact IHy].
Qed.
Lemma down_application x : Typed ε x BC.carrier -> Typed ε(down_at x)Old.carrier.
Proof. intro H;unfold down_at;rewrite lift_closed_zero;eapply arrow_application;[apply down_typed|exact H]. Qed.

(** Open the output generation algebra before consuming source Gen4.
    The source motive is P(down x):U4, not an output-generation fibre. *)
Definition transported x := NApp(NVar 200)(Down x).
Definition transport_motive := NLam 201 BC.C(transported(NVar 201)).
Definition transport_pair := nlams[(201,BC.C);(202,BC.C);
 (206,transported(NVar 201));(207,transported(NVar 202))]
 (napps(NVar 205)[Down(NVar 201);Down(NVar 202);NVar 206;NVar 207]).
Definition transport_type := close(npis[(0,BC.C);(1,BC.G(NVar 0))]
 (NApp(NClosed L.gen)(Down(NVar 0))))eq_refl.
Definition transport := close(nlams([(0,BC.C);(1,BC.G(NVar 0))]++L.gen_fields)
 (napps(NVar 1)([transport_motive]++
  map(fun t=>NVar(300+Old.tag_number t))Old.tags++[transport_pair])))eq_refl.
Theorem transport_type_sorted : Typed ε transport_type(𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem transport_typed : Typed ε transport transport_type.
Proof. RkCheck.certify_with 2048. Qed.
End ResourceCarrierBridge.
Print Assumptions ResourceCarrierBridge.down_typed.
Print Assumptions ResourceCarrierBridge.down_atom_beta.
Print Assumptions ResourceCarrierBridge.down_pair_beta.
Print Assumptions ResourceCarrierBridge.down_quote_beta.
Print Assumptions ResourceCarrierBridge.transport_typed.
