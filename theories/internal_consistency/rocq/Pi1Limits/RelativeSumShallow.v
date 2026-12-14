(** The paired reading of a bounded matrix. Only the two inputs need the
    advertised margin. Their represented sum can be any natural. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax HSetoidSemantics FullNATInterpretation SumInterpretation RelationalInterpretation.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require RelativeDomain RelativeMatrix RelativeHLogic RelativeR RelativeRecovery
 RelativeCardOrdinalTests RelativeSumMargin RelativeSumInstall.
Unset Implicit Arguments.
Section Objects.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variable fixed:certificate.
Local Abbreviation graph := (RelativeSumMargin.addition B M).
Local Abbreviation domain := (RelativeDomain.margin B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation H v p := (reads v(RelativeMatrix.matrix p)).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Definition pairs n (w v:hs_valuation M) := forall i,
 domain 0(w i) /\ domain n(v(2*i)) /\ domain n(v(S(2*i))) /\ graph(v(2*i))(v(S(2*i)))(w i).
Lemma extend n w v x u z (old:pairs n w v)(nx:domain 0 x)(nu:domain n u)(nz:domain n z)
 (row:graph u z x):pairs n (ext x w)(ext u(ext z v)).
Proof.
 intros[|i];[exact(conj nx(conj nu(conj nz row)))|].
 replace(2*S i)with(S(S(2*i)))by lia;exact(old i).
Qed.
Lemma components n w v (fits:pairs n w v) j:domain n(v j).
Proof.
 pose proof(Nat.div_mod j 2 ltac:(lia))as e.
 pose proof(Nat.mod_upper_bound j 2 ltac:(lia))as b.
 destruct(fits(j/2))as[_ [left [right _]]].
 destruct(j mod 2)as[|[|t]];[replace j with(2*(j/2))at 1 by lia;exact left|
 replace j with(S(2*(j/2)))at 1 by lia;exact right|lia].
Qed.
Lemma atom_case n k op i j t w v (fits:pairs n w v)(sc:scoped k(atom op i j t)=true):
 H w(atom op i j t) <-> H v(sum_matrix(atom op i j t)).
Proof.
 assert(wf:formula_wf TPred(atom op i j t)=true)by(destruct op;reflexivity).
 assert(bd:bounded(atom op i j t))by(destruct op;constructor).
 pose proof(proj1(delta0b_correct TPred _)(sum_matrix_delta0(atom op i j t)))as[sw sb].
 transitivity(reads w(ordinary(atom op i j t))).
 { symmetry;apply(RelativeMatrix.absolute B M hm _ bd 0 k w wf sc);intros u _;exact(proj1(fits u)). }
 transitivity(reads v(ordinary(sum_matrix(atom op i j t)))).
 { apply RelativeSumInstall.atomic_row;[exact hm|exact fixed|intro a;exact(proj2(proj2(proj2(fits a))))]. }
 apply(RelativeMatrix.absolute B M hm _ sb 0 (2*k) v sw (@sum_matrix_scoped _ _ bd wf sc)).
 intros a _;apply(RelativeDomain.monotone B M hm 0 n);[lia|exact(components n w v fits a)].
Qed.
Theorem correspondence p (bd:bounded p):forall n k w v,formula_wf TPred p=true ->
 scoped k p=true -> pairs n w v -> (H w p <-> H v(sum_matrix p)).
Proof.
 induction bd as[a b|f a|f a b|f a b c|p bp ih|p q bp ih bq jh|t p fresh bp ih];
   intros n k w v wf sc fit.
 - apply andb_true_iff in wf as[wa wb].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->].
   exact(atom_case n k equal i j i w v fit sc).
 - apply andb_true_iff in wf as[wf wa].
   destruct(predicate_term_is_variable a wa)as[i ->]. destruct f as[|f];[|discriminate].
   exact(atom_case n k is_zero i i i w v fit sc).
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[wf wa] wb].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->].
   destruct f as[|[|[|f]]];[exact(atom_case n k order i j i w v fit sc)|
    exact(atom_case n k next i j i w v fit sc)|exact(atom_case n k power i j i w v fit sc)|discriminate].
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[[wf wa] wb] wc].
   destruct(predicate_term_is_variable a wa)as[i ->],(predicate_term_is_variable b wb)as[j ->],
     (predicate_term_is_variable c wc)as[m ->].
   destruct f as[|[|f]];[exact(atom_case n k plus i j m w v fit sc)|
    exact(atom_case n k times i j m w v fit sc)|discriminate].
 - change((H w p->B)<->(H v(sum_matrix p)->B));now rewrite(ih n k w v wf sc fit).
 - apply andb_true_iff in wf as[wp wq];apply andb_true_iff in sc as[sp sq].
   change((H w p->H w q)<->(H v(sum_matrix p)->H v(sum_matrix q))).
   now rewrite(ih n k w v wp sp fit),(jh n k w v wq sq fit).
 - cbn [formula_wf] in wf;repeat rewrite andb_true_iff in wf;destruct wf as[[[_ _] wt] wp].
   destruct(predicate_term_is_variable t wt)as[[|j] ->];[discriminate|].
   cbn[scoped scoped_term]in sc;repeat rewrite andb_true_iff in sc;destruct sc as[[_ sj] sp].
   destruct(fit j)as[nc [na [nb root]]].
   change((forall x,H(ext x w)(Rel2 0(Var 0)(Var(S j)))->H(ext x w)p)<->
    (forall z,H(ext z v)(Rel2 0(Var 0)(Var(2*S j)))->forall u,
    H(ext u(ext z v))(Rel2 0(Var 0)(Var(2*S j)))->H(ext u(ext z v))(sum_matrix p))).
   replace(2*S j)with(S(S(2*j)))by lia.
   assert(ow:forall x,H(ext x w)(Rel2 0(Var 0)(Var(S j))) <->ord x(w j))
     by(intro;apply RelativeHLogic.alternative).
   assert(oz:forall z,H(ext z v)(Rel2 0(Var 0)(Var(S(S(2*j))))) <->ord z(v(S(2*j))))
     by(intro;apply RelativeHLogic.alternative).
   assert(ou:forall z u,H(ext u(ext z v))(Rel2 0(Var 0)(Var(S(S(2*j))))) <->ord u(v(2*j)))
     by(intros;apply RelativeHLogic.alternative).
   assert(child:forall x u z,ord x(w j)->ord u(v(2*j))->ord z(v(S(2*j)))->graph u z x->
     (H(ext x w)p <-> H(ext u(ext z v))(sum_matrix p))).
   { intros x u z xc ua zb row;apply(ih n(S k));try assumption.
     exact(extend n w v x u z fit (RelativeMatrix.order_down B M hm 0 x(w j)nc xc)
       (RelativeMatrix.order_down B M hm n u(v(2*j))na ua)
       (RelativeMatrix.order_down B M hm n z(v(S(2*j)))nb zb)row). }
   split.
   + intros all z zb u ua;apply oz in zb;apply ou in ua.
     apply RelativeHLogic.stable;intro deny.
     apply(RelativeSumInstall.subpair B M hm fixed _ _ _ _ _ root ua zb).
     intros[x [xc row]];apply deny,(proj1(child x u z xc ua zb row)),all,(proj2(ow x)),xc.
   + intros all x xc;apply ow in xc;apply RelativeHLogic.stable;intro deny.
     apply(RelativeSumInstall.coverage B M hm fixed _ _ _ _ root xc).
     intros[u [z [ua [zb row]]]];apply deny,(proj2(child x u z xc ua zb row)),all;
       [apply(proj2(oz z)),zb|apply(proj2(ou z u)),ua].
Qed.
End Objects.
Print Assumptions correspondence.
