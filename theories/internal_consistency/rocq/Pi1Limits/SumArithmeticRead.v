(** Combine the fixed ordinary-EA pair laws with single-coordinate graph
    readback. Only the free coordinate slots must be deep ordinals. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HInterpretation HFiniteMarginSemantics
 RelationalInterpretation EAInterpretation FullNATInterpretation SumInterpretation.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeRecovery RelativeMatrix
 RelativeCardCore RelativeCardEntry RelativeCardOrdinals RelativeCardSchemeTerms RelativeCardSchemeTruth
 RelativeCardReadAtoms RelativeCardReadMatrix RelativeCardSourceActual RelativeSumCone RelativeSumMatrix
 SumArithmeticSeed SumArithmeticInstall.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variables l r:hs_carrier M.
Local Abbreviation core:=(RelativeCardCore.core B M).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Local Abbreviation valid:=(RelativeCardSchemeTerms.valid B M).
Local Abbreviation parts:=(RelativeSumMatrix.coordinates B M l r).
Local Abbreviation holds:=(RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation reads:=(RelativeRecovery.interpret B M).
Variables (cl:core l)(cr:core r)(apart:RelativeHLogic.eqv B M l r->B)
 (graphs:RelativeCardReadAtoms.graphs B M l r)(words:SumArithmeticSeed.proofs).
Lemma coord k w v (pieces:parts k w v) i (fit:i<2*k):N(v i).
Proof.
 pose proof(Nat.div_mod i 2 ltac:(lia))as bound;pose proof(Nat.mod_upper_bound i 2 ltac:(lia))as parity.
 destruct(pieces (i/2)ltac:(lia))as[first[second _]].
 destruct(i mod 2)as[|[|t]];[replace i with(2*(i/2))at 1 by lia;exact first|
  replace i with(S(2*(i/2)))at 1 by lia;exact second|lia].
Qed.
Lemma atomic k op i j t w v (original:valid w)(pieces:parts k w v)
 (hi:i<k)(hj:j<k)(ht:t<k)(sc:scoped k(atom op i j t)=true):
 holds w(ea_double_superexp_translation(atom op i j t)) <->
 reads v(RelativeMatrix.matrix(sum_matrix(atom op i j t))).
Proof.
 pose(p:=atom op i j t). assert(wf:formula_wf TPred p=true)by(destruct op;reflexivity).
 assert(bd:bounded p)by(destruct op;constructor).
 pose proof(@sum_matrix_scoped p k bd wf sc)as ss.
 destruct(proj1(delta0b_correct TPred _)(sum_matrix_delta0 p))as[sw sb].
 pose(u:=RelativeCardEntry.extend M (2*k) v l r).
 assert(same:forall a,a<2*k->u a=v a) by(apply RelativeCardEntry.preserve).
 assert(cu:valid u).
 { intro a;unfold u,RelativeCardEntry.extend;destruct(a<?2*k)eqn:lt.
   - apply RelativeCardCore.natural_in_core;[exact hm|apply(coord k w v pieces a),Nat.ltb_lt,lt].
   - destruct(a=?2*k);assumption. }
 assert(within:forall a,a=i \/ a=j \/ a=t->a<k)by(intros a choose;destruct choose as [e|[e|e]];subst;assumption).
 transitivity(holds u(ea_superexp_translation(sum_matrix p))).
 - apply(SumArithmeticInstall.at_layout B M hm l r cl cr apart words op i j t w u original cu).
   + intros a ha;pose proof(within a ha)as h;rewrite !same by lia;destruct(pieces a h)as[one[two _]];auto.
   + intros a ha;pose proof(within a ha)as h;rewrite !same by lia;exact(proj2(proj2(pieces a h))).
 - transitivity(reads u(RelativeMatrix.matrix(sum_matrix p))).
   + apply(RelativeCardReadMatrix.correspondence B M hm l r cl cr apart graphs
      RelativeCardSourceActual.tower_certificates _ sb (2*k) u sw ss cu).
     intros a ha;rewrite same by assumption;exact(coord k w v pieces a ha).
   + apply(RelativeHLogic.ext B M _ (2*k));[apply hfm_matrix_scoped;[apply full_nat_interpretation_scoped|exact ss]|exact same].
Qed.
Theorem agreement : RelativeSumMatrix.atomic_agreement B M l r.
Proof.
 intros p kind k w v wf sc vw fit.
 destruct p as[a b|f a|f a b|f a b c| | |];try discriminate.
 - apply andb_true_iff in wf as[wa wb]. destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->].
   pose proof sc as inside;apply andb_true_iff in inside as[ii jj];apply Nat.ltb_lt in ii,jj.
   exact(atomic k equal i j i w v vw fit ii jj ii sc).
 - apply andb_true_iff in wf as[wf wa]. destruct(predicate_term_is_variable a wa)as[i ->];destruct f as[|f];[|discriminate].
   pose proof sc as ii;apply Nat.ltb_lt in ii. exact(atomic k is_zero i i i w v vw fit ii ii ii sc).
 - cbn [formula_wf]in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[wf wa] wb].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->].
   pose proof sc as inside;apply andb_true_iff in inside as[ii jj];apply Nat.ltb_lt in ii,jj.
   destruct f as[|[|[|f]]];[exact(atomic k order i j i _ _ vw fit ii jj ii sc)|
    exact(atomic k next i j i _ _ vw fit ii jj ii sc)|exact(atomic k power i j i _ _ vw fit ii jj ii sc)|discriminate].
 - cbn [formula_wf]in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[[wf wa] wb] wc].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->],(predicate_term_is_variable c wc)as[t ->].
   pose proof sc as inside;cbn [scoped]in inside;repeat rewrite andb_true_iff in inside;destruct inside as[[ii jj] tt];apply Nat.ltb_lt in ii,jj,tt.
   destruct f as[|[|f]];[exact(atomic k plus i j t _ _ vw fit ii jj tt sc)|exact(atomic k times i j t _ _ vw fit ii jj tt sc)|discriminate].
Qed.
End Objects.
Print Assumptions agreement.
