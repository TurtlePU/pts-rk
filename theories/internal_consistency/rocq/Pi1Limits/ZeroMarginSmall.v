(** Missing a fixed numeral suffices for arbitrary bounded matrices in the
    ordinary margin-zero translation, with an arbitrary answer for falsity. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Bool.Bool Lia.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics
 HSetoidSemantics FullNATInterpretation HFiniteMarginSemantics HFiniteMarginConsequence HSmallDomain.
From EqualityPatterns Require Standard.
From Pi1Reification Require Levels.
From Pi1Limits Require ZeroMarginLaws ZeroMarginNames ZeroMarginMatrix
 RelativeHLogic RelativeR RelativeDomain RelativeSumMargin RelativeRecovery ConstructiveMargin.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Section Small.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Local Abbreviation num:=(RelativeSumMargin.numeral B M).
Variable bound:nat.
Variable missing:(exists x,num bound x)->B.
Lemma valuation k rho (fit:forall i,i<k->RelativeDomain.margin B M 0(rho i)):
 RelativeR.J B(exists sigma:nat->N,forall i,i<k->num(N.to_nat(sigma i))(rho i)).
Proof.
 induction k as[|k ih];intro deny.
 - apply deny;exists(fun _=>0%N);intros;lia.
 - apply(ih(fun i lt=>fit i ltac:(lia)));intros[v nv].
   pose proof(proj1(RelativeDomain.at_margin B M 0 (fun _=>rho k))(fit k ltac:(lia)))as[nat_k _].
   apply(ZeroMarginNames.missing B M hm bound missing _ nat_k);intros[i [lt ni]].
   apply deny;exists(fun t=>if Nat.eq_dec t k then N.of_nat i else v t).
   intros t le;destruct(Nat.eq_dec t k)as[->|ne];[now rewrite Nat2N.id|apply nv;lia].
Qed.
Theorem from_truth (fixed:ZeroMarginLaws.certificate) phi (ok:pi1_pred_sentenceb phi=true)
 (standard:Levels.truth phi) rho: RelativeRecovery.interpret B M rho(full_nat_translation 0 phi).
Proof.
 destruct(hfm_accepted_decompose phi ok)as(k&q&pos&->&bd&wf&sc).
 apply(ConstructiveMargin.prefix B M 0 k q rho);intros tau fit _.
 apply RelativeHLogic.stable;intro deny;apply(valuation k tau fit);intros[sigma names].
 set(gamma:=hfm_anchor_valuation M k tau).
 set(v:=fun i=>if i <? k then sigma i else sigma 0).
 assert(all:forall i,num(N.to_nat(v i))(gamma i)).
 { intro i;unfold v,gamma,hfm_anchor_valuation;destruct(i <? k)eqn:lt;apply names;[now apply Nat.ltb_lt|exact pos]. }
 apply deny,(proj1(RelativeHLogic.ext B M _ k(full_nat_translation_scoped 0 k q sc)
  gamma tau(hfm_anchor_agrees M k tau))).
 apply(proj2(ZeroMarginMatrix.bounded_matrix B M hm fixed q bd wf gamma v all)),RelativeR.unit.
 exact(hsd_standard_prefix_matrix k q standard v).
Qed.
Theorem from_double (fixed:ZeroMarginLaws.certificate) phi (ok:pi1_pred_sentenceb phi=true)
 (source:Provable TEA(ea_double_superexp_translation phi)) rho:
 RelativeRecovery.interpret B M rho(full_nat_translation 0 phi).
Proof.
 apply(from_truth fixed phi ok);intro v.
 apply ea_double_superexp_translation_standard,Standard.sound,source.
Qed.
End Small.
Print Assumptions from_truth.
Print Assumptions from_double.
