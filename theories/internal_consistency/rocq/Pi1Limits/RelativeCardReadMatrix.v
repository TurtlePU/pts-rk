(** Compare the guarded EA matrix with Hw's ambient H matrix. At a bounded
    quantifier a cardinal below the bound has an ordinal representative;
    transport of EA truth returns the answer to the original cardinal. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax HSetoidSemantics RelationalInterpretation HInterpretation EAInterpretation
 SuperexponentialCut HOrdinalSuperexponential.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeMatrix
 RelativeCardCore RelativeCardZero RelativeCardOrdinals RelativeCardOrdinalTests RelativeCardOrdinalWitness
 RelativeCardSchemeTerms RelativeCardSchemeTruth RelativeCardSchemeMatrix RelativeCardSchemeCut
 RelativeCardReadAtoms.
Unset Implicit Arguments.
Section Objects.
Variable B : Prop.
Variable M : h_setoid_structure.
Variable hm : RelativeRecovery.laws B M.
Local Abbreviation core := (RelativeCardCore.core B M).
Local Abbreviation N := (RelativeCardOrdinals.natural_core B M).
Local Abbreviation ord_le := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation valid := (RelativeCardSchemeTerms.valid B M).
Local Abbreviation ext := (hs_extend M).
Variables l r : hs_carrier M.
Variables (cl:core l)(cr:core r)(apart:RelativeHLogic.eqv B M l r->B).
Variable graphs : RelativeCardReadAtoms.graphs B M l r.
Variable cert : hse_tower_certificates.
Local Abbreviation holds := (RelativeCardSchemeTruth.holds B M l r).
Local Abbreviation EA v p := (holds v (ea_superexp_translation p)).
Local Abbreviation Hread v p := (RelativeRecovery.interpret B M v (RelativeMatrix.matrix p)).
Definition fit k (v:hs_valuation M) := forall i,i<k->N(v i).
Lemma under k v x (old:fit k v)(nx:N x):fit(S k)(ext x v).
Proof. intros[|i] hi;[exact nx|apply old;lia]. Qed.

Theorem correspondence p (bd:bounded p):forall k v,formula_wf TPred p=true ->
 scoped k p=true -> valid v -> fit k v -> (EA v p <-> Hread v p).
Proof.
 induction bd as[a b|f a|f a b|f a b c|p bp ih|p q bp ih bq jh|t p fresh bp ih];
   intros k v wf sc vv enough.
 - apply andb_true_iff in wf as[wa wb].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->].
   apply andb_true_iff in sc as[si sj].
   apply RelativeCardReadAtoms.equality;try assumption;apply enough,Nat.ltb_lt;assumption.
 - apply andb_true_iff in wf as[wf wa].
   destruct(predicate_term_is_variable a wa)as[i ->]. destruct f as[|f];[|discriminate].
   apply RelativeCardReadAtoms.zero_at;assumption.
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[wf wa] wb].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->].
   apply andb_true_iff in sc as[si sj].
   assert(ni:N(v i))by(apply enough,Nat.ltb_lt,si).
   assert(nj:N(v j))by(apply enough,Nat.ltb_lt,sj).
   destruct f as[|[|[|f]]];[apply RelativeCardReadAtoms.order|apply RelativeCardReadAtoms.successor|
    apply RelativeCardReadAtoms.exp_at|discriminate];assumption.
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[[_ wa] wb] wc].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->],
     (predicate_term_is_variable c wc)as[m ->].
   cbn[scoped scoped_term]in sc;repeat rewrite andb_true_iff in sc;destruct sc as[[si sj] sm].
   apply RelativeCardReadAtoms.binary_graph;try assumption;apply enough,Nat.ltb_lt;assumption.
 - change ((EA v p->B)<->(Hread v p->B)). now rewrite(ih k v wf sc vv enough).
 - apply andb_true_iff in wf as[wp wq];apply andb_true_iff in sc as[sp sq].
   change ((EA v p->EA v q)<->(Hread v p->Hread v q)).
   now rewrite(ih k v wp sp vv enough),(jh k v wq sq vv enough).
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[[_ _] wt] wp].
   destruct(predicate_term_is_variable t wt)as[[|j] ->];[discriminate|].
   cbn[scoped scoped_term]in sc;repeat rewrite andb_true_iff in sc;destruct sc as[[_ sj] sp].
   apply Nat.ltb_lt in sj. assert(nb:N(v j))by(apply enough;lia).
   pose(bound:=Rel2 0 (Var 0)(Var(S j))).
   change ((forall a,core a->holds(ext a v)superexp_cut_template->EA(ext a v)bound->EA(ext a v)p)
      <->(forall x,Hread(ext x v)bound->Hread(ext x v)p)).
   assert(hbound:forall x,Hread(ext x v)bound <-> ord_le x (v j))
     by(intro;apply RelativeHLogic.alternative).
   assert(ebound:forall a,core a->EA(ext a v)bound <-> RelativeCardZero.below B M a (v j)).
   { intros a ca. apply (RelativeCardReadAtoms.order_at B M l r hm cl cr apart (ext a v) 0 (S j)).
     exact(RelativeCardSchemeTerms.extended B M v a ca vv). }
   assert(child:forall x,N x -> EA(ext x v)p <-> Hread(ext x v)p).
   { intros x nx. apply(ih(S k));try assumption.
     - apply RelativeCardSchemeTerms.extended;[apply RelativeCardCore.natural_in_core;assumption|exact vv].
     - apply under;assumption. }
   split.
   + intros all x low. pose proof(proj1(hbound x)low)as xb.
     pose proof(RelativeCardOrdinalWitness.segment_natural B M hm x (v j) nb xb)as nx.
     pose proof(RelativeCardCore.natural_in_core B M hm x nx)as cx.
     apply(proj1(child x nx)),(all x cx).
     * exact(RelativeCardSchemeCut.single B M hm l r cl cr apart cert (ext x v)
         (RelativeCardSchemeTerms.extended B M v x cx vv)nx).
     * apply(proj2(ebound x cx)),(proj2(RelativeCardOrdinalTests.order B M hm x (v j) nx nb)),xb.
   + intros all a ca _ low. apply(RelativeCardSchemeTruth.stable B M l r _ (ext a v)).
     intro deny;apply(RelativeCardOrdinalWitness.downward B M hm a (v j) ca nb (proj1(ebound a ca)low)).
     intros[x [nx [xb ax]]]. apply deny.
     apply(proj2(RelativeCardSchemeMatrix.at_equivalent B M hm l r cl cr apart
       (ea_superexp_translation p) v a x vv ca (RelativeCardCore.natural_in_core B M hm x nx)ax)).
     apply(proj2(child x nx)),all,(proj2(hbound x)),xb.
Qed.
End Objects.
Print Assumptions correspondence.
