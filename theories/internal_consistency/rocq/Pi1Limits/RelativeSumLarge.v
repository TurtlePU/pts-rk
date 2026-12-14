(** Read the pair translation at margin n back at the entire natural
    domain when the numeral 2n exists. All witness eliminations use B. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation
 FullNATInterpretation HFullNatGraphLaws SumInterpretation.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeHLogic RelativeR RelativeRecovery
 RelativeSumMargin RelativeSumRules RelativeSumShallow.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variable fixed:certificate.
Variable base:Provable TH hfg_add_zero_statement.
Variable step:Provable TH hfg_add_successor_statement.
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation domain := (RelativeDomain.margin B M).
Local Abbreviation pairs := (RelativeSumShallow.pairs B M).
Theorem prefix n t (nt:RelativeSumMargin.numeral B M(2*n)t) p:
 pi1_matrixb p=true->formula_wf TPred p=true->forall k w v,scoped k p=true->pairs n w v->
 reads v(full_nat_translation n(sum_translation p))->reads w(full_nat_translation 0 p).
Proof.
 revert p;fix recur 1;intros p pi wf k w v sc fit src.
 rewrite sum_translation_unfold in src;destruct(boundedb p)eqn:bd.
 - pose proof(boundedb_sound p bd)as bp.
   destruct(proj1(delta0b_correct TPred _)(sum_matrix_delta0 p))as[sw sb].
   apply(proj2(RelativeMatrix.absolute B M hm p bp 0 k w wf sc (fun i _=>proj1(fit i)))).
   apply(proj2(RelativeSumShallow.correspondence B M hm fixed p bp n k w v wf sc fit)).
   exact(proj1(RelativeMatrix.absolute B M hm _ sb n (2*k)v sw (@sum_matrix_scoped p k bp wf sc)
     (fun i _=>RelativeSumShallow.components B M n w v fit i))src).
 - assert(under:match p with All q=>pi1_matrixb q|_=>false end=true)
      by(rewrite sum_pi1_matrixb_unfold,bd in pi;exact pi).
   destruct p as[a b|f a|f a b|f a b c|p q|p|p];try discriminate.
   intros x nx. pose proof(proj1(RelativeMatrix.scope_margin B M 0 x w)nx)as dx.
   pose proof(proj1(proj1(RelativeDomain.at_margin B M 0(fun _=>x))dx))as natural.
   apply RelativeHLogic.stable;intro deny.
   apply(RelativeSumRules.decompose B M hm base step n t nt x natural).
   intros[u [z [du [dz row]]]]. apply deny.
   apply(recur p under wf (S k)(ext x w)(ext u(ext z v)) sc
      (RelativeSumShallow.extend B M n w v x u z fit dx du dz row)).
   exact(src z (proj2(RelativeMatrix.scope_margin B M n z v)dz)
      u (proj2(RelativeMatrix.scope_margin B M n u(ext z v))du)).
Qed.
Theorem from_numeral n t (nt:RelativeSumMargin.numeral B M(2*n)t) phi
 (accepted:pi1_pred_sentenceb phi=true)(pair_proof:Provable TH(full_nat_translation n(sum_translation phi)))
 rho:reads rho(full_nat_translation 0 phi).
Proof.
 assert(info:formula_wf TPred phi=true /\ closed phi=true /\ pi1_matrixb phi=true).
 { unfold pi1_pred_sentenceb in accepted;repeat rewrite andb_true_iff in accepted;tauto. }
 destruct info as[wf [scope pi]].
 apply RelativeHLogic.stable;intro deny.
 apply(RelativeSumMargin.prefix B M 0 (2*n)t nt);intros[z [nz _]].
 pose proof(RelativeSumMargin.small B M hm 0 n (2*n)t z nt nz ltac:(lia))as mz.
 pose proof(RelativeDomain.monotone B M hm 0 n z ltac:(lia)mz)as m0.
 pose proof(RelativeSumRules.zero B M hm base z z (RelativeSumMargin.numeral_natural B M hm 0 z nz) nz)as row.
 pose(v:=fun _:nat=>z).
 assert(fit:pairs n v v)by(intro i;exact(conj m0(conj mz(conj mz row)))).
 apply deny,(proj1(RelativeHLogic.ext B M (full_nat_translation 0 phi) 0
     (full_nat_translation_scoped 0 0 phi scope)v rho ltac:(intros i hi;lia))).
 exact(prefix n t nt phi pi wf 0 v v scope fit (RelativeHLogic.sound B M hm _ pair_proof v)).
Qed.
End Objects.
Print Assumptions prefix.
Print Assumptions from_numeral.
