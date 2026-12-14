(** Transport a checked finite open beta schema to arbitrary original
    payloads. The assembler must succeed; there is no fallback term. *)
From Stdlib Require Import Lists.List.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes.
From PTSrk.SelfConsistency Require Import NamedTemplates.
Import ListNotations.
Module NamedOpenBeta.
Import CommonCodes NamedTemplates.NamedTemplates.

Definition scoped t xs
 (ok:match assemble t xs with Some _=>true|None=>false end=true):Term nat(length xs).
Proof. destruct(assemble t xs);[exact t0|discriminate]. Defined.
Lemma scoped_assembled t xs ok:assemble t xs=Some(scoped t xs ok).
Proof. unfold scoped;destruct(assemble t xs);[reflexivity|discriminate]. Qed.
Fixpoint values {n}(xs:list(Term nat n)):Fin(length xs)->Term nat n:=
 match xs as ys return Fin(length ys)->Term nat n with
 |[]=>fun i=>match i with end
 |x::ys=>fin_match x(values ys)
 end.
Definition valuation {n} xs(rho:Fin(length xs)->Term nat n):environment n:=
 fun x=>option_map rho(lookup xs x).

Theorem schema_beta {n} t u xs ok_t ok_u
 (rho:Fin(length xs)->Term nat n)(a b:Term nat n):
 scoped t xs ok_t =ᵝ scoped u xs ok_u ->
 evaluate t(valuation xs rho)=Some a ->
 evaluate u(valuation xs rho)=Some b -> a =ᵝ b.
Proof.
 intros H Ha Hb.
 assert(E:forall v,evaluate v(valuation xs rho)=
  option_map(replace rho)(assemble v xs)).
 { intro v;rewrite assemble_evaluate;apply evaluate_replace.
   intro x;unfold valuation,names;destruct(lookup xs x);reflexivity. }
 rewrite E,(scoped_assembled t xs ok_t) in Ha.
 rewrite E,(scoped_assembled u xs ok_u) in Hb;cbn[option_map]in Ha,Hb.
 injection Ha as <-;injection Hb as <-;apply replace_equiv;exact H.
Qed.
End NamedOpenBeta.
Print Assumptions NamedOpenBeta.schema_beta.
