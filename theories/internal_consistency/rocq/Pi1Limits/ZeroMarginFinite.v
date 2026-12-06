(** The finite H test uses the same negative numeral as the large-domain
    theorem. Its level bounds both the prescribed numeral and every
    coordinate of the standard tuple. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Lia.
From Hw Require Import Theories Syntax EAInterpretation HSetoidSemantics
 HStandardNumerals FullNATInterpretation HFiniteMarginSemantics.
From AppendixA Require FiniteModel.
From CutTransfer Require Ground.
From Pi1Reification Require Levels.
From Pi1Limits Require ZeroMarginLaws ZeroMarginMatrix ZeroMarginSmall ConstructiveMargin
 RelativeHLogic RelativeR RelativeDomain RelativeSumMargin RelativeRecovery FirstOrderModel.
Unset Implicit Arguments.
Local Open Scope nat_scope.
Module F:=FiniteModel.
Lemma agreement k p:forall v,RelativeRecovery.interpret False(F.model k)v p <->
                            hs_formula_denote(F.model k)v p.
Proof.
 induction p as [a b|f a|f a b|f a b c|p ih q jh|p ih|p ih];intro v;
 try match goal with |- _ <-> hs_formula_denote _ _ ?a =>
    solve[change(RelativeR.J False(hs_formula_denote(F.model k)v a)<->hs_formula_denote(F.model k)v a);
     destruct(F.sat_dec k a v);unfold RelativeR.J;tauto] end.
 - cbn [RelativeRecovery.interpret hs_formula_denote];now rewrite ih,jh.
 - cbn [RelativeRecovery.interpret hs_formula_denote];now rewrite ih.
 - cbn [RelativeRecovery.interpret hs_formula_denote];apply FirstOrderModel.all_ext;intro x;apply ih.
Qed.
Lemma laws k:RelativeRecovery.laws False(F.model k).
Proof. intros tag p ax v;apply agreement;exact(F.base_model k tag p ax v). Qed.
Lemma named k i (fit:i<=k):RelativeSumMargin.numeral False(F.model k)i(F.ordinal_element k i fit).
Proof.
 set(x:=F.ordinal_element k i fit).
 apply(proj2(agreement k (hsn_numeral_template i)(fun _=>x))).
 apply(proj1(hs_formula_denote_ext (F.model k)(hs_extend (F.model k)x(fun _=>x))(fun _=>x)(hsn_numeral_template i) ltac:(intros[|j];reflexivity))).
 exact(F.numeral_witness k i fit (fun _=>x)).
Qed.
Definition large n phi:=forall B M, RelativeRecovery.laws B M->forall t,
 RelativeSumMargin.numeral B M(2*n)t->forall v,RelativeRecovery.interpret B M v(full_nat_translation 0 phi).
Theorem standard (fixed:ZeroMarginLaws.certificate) n phi (ok:pi1_pred_sentenceb phi=true)
 (on_large:large n phi):Levels.truth phi.
Proof.
 destruct(hfm_accepted_decompose phi ok)as(a&q&pos&->&bd&wf&sc).
 apply Levels.all_inputs;[exact sc|];intros xs len.
 pose(k:=Nat.max(2*n)(Ground.largest xs)).
 assert(fit:forall i,nth i xs 0<=k) by (intro i;unfold k;pose proof(Ground.fits xs i);lia).
 pose(v:=fun i=>F.ordinal_element k (nth i xs 0)(fit i)).
 assert(names:forall i,RelativeSumMargin.numeral False(F.model k)(N.to_nat(Ground.assignment xs i))(v i))
 by(intro i;unfold Ground.assignment;rewrite Nat2N.id;apply named).
 assert(domain:forall i,i<a->RelativeDomain.margin False(F.model k)0(v i)).
 { intros i _;apply(proj2(RelativeDomain.at_margin False (F.model k)0(fun _=>v i)));split;
    [exact(RelativeSumMargin.numeral_natural False _ (laws k) _ _ (names i))|apply RelativeHLogic.refl,laws]. }
 pose(full:=on_large False(F.model k)(laws k) _ (named k (2*n)(Nat.le_max_l _ _)) (fun i=>v(a+i))).
 pose(row:=ConstructiveMargin.specialize False _ 0 a q _ full v domain (fun _=>eq_refl)).
 pose(answer:=proj1(ZeroMarginMatrix.bounded_matrix False _ (laws k) fixed q bd wf _ _ names)row).
 destruct(ZeroMarginMatrix.test q bd (Ground.assignment xs));[assumption|exfalso;now apply answer].
Qed.
Print Assumptions standard.
