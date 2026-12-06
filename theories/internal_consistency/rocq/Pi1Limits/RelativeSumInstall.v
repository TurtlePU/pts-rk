(** Install the fixed H sentences under one arbitrary answer. Every
    represented output may lie at the very top of the natural domain. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax HSetoidSemantics FullNATInterpretation HFullNatGraphs
 RelationalInterpretation HOrdinalGraphs SumInterpretation.
From Pi1Limits Require Import RelativeSumLocal.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeR RelativeRecovery RelativeCardOrdinals
 RelativeCardOrdinalTests RelativeCardPairs RelativeCardSets RelativeSumMargin RelativeSumRules.
Unset Implicit Arguments.

Section Install.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variable packet:certificate.
Local Abbreviation J := (RelativeR.J B).
Local Abbreviation reads := (RelativeRecovery.interpret B M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation ord := (RelativeCardOrdinalTests.ordinal_le B M).
Local Abbreviation graph := (RelativeSumMargin.addition B M).
Local Abbreviation nat_obj := (RelativeDomain.natural B M).

Lemma read_order v i j:reads v(leO i j) <-> ord(v i)(v j).
Proof. apply RelativeHLogic.alternative. Qed.
Lemma read_add v i j k:reads v(addO i j k) <-> graph(v i)(v j)(v k).
Proof. apply RelativeSumRules.add_read. Qed.
Theorem subpair a b c u v (root:graph a b c)(left:ord u a)(right:ord v b):
 J(exists x,ord x c /\ graph u v x).
Proof.
 pose(env:=ext a(ext b(ext c(ext u(fun _=>v))))).
 pose proof(RelativeHLogic.sound B M hm _ (subset packet)(fun _=>v) v u c b a)as h.
 specialize(h(proj2(read_add env 0 1 2)root)(proj2(read_order env 3 0)left)(proj2(read_order env 4 1)right)).
 apply RelativeHLogic.existential in h. intro deny;apply h;intros[x row];apply deny;exists x.
 rewrite RelativeHLogic.conjunction,read_order,read_add in row;exact row.
Qed.
Theorem coverage a b c x (root:graph a b c)(low:ord x c):
 J(exists u v,ord u a /\ ord v b /\ graph u v x).
Proof.
 pose(env:=ext a(ext b(ext c(fun _=>x)))).
 pose proof(RelativeHLogic.sound B M hm _ (cover packet)(fun _=>x) x c b a)as h.
 specialize(h(proj2(read_add env 0 1 2)root)(proj2(read_order env 3 2)low)).
 apply RelativeHLogic.existential in h. intro deny;apply h;intros[u h'].
 apply RelativeHLogic.existential in h'. apply h';intros[v row];apply deny;exists u,v.
 rewrite !RelativeHLogic.conjunction,!read_order,read_add in row;exact row.
Qed.

Lemma read_ren f p v:reads v(ordinary(ren f p)) <-> reads(fun i=>v(f i))(ordinary p).
Proof.
 unfold ordinary,full_nat_translation. rewrite translate_ren by apply full_nat_interpretation_scoped.
 apply RelativeCardSets.renamed.
Qed.
Theorem atomic_row op i j k w v (pairs:forall t,graph(v(2*t))(v(S(2*t)))(w t)):
 reads w (ordinary(atom op i j k)) <-> reads v (ordinary(sum_matrix(atom op i j k))).
Proof.
 pose(env:=ext (w i)(ext (w j)(ext (w k)(ext (v(2*i))(ext (v(S(2*i)))
    (ext (v(2*j))(ext (v(S(2*j)))(ext(v(2*k))(ext (v(S(2*k)))(fun _=>v(S(2*k)))))))))))).
 pose proof(RelativeHLogic.sound B M hm _ (atomic packet op)(fun _=>v(S(2*k)))
   (v(S(2*k)))(v(2*k))(v(S(2*j)))(v(2*j))(v(S(2*i)))(v(2*i))(w k)(w j)(w i))as h.
 change(reads env(body op))in h.
 specialize(h (proj2(read_add env 3 4 0)(pairs i))
   (proj2(read_add env 5 6 1)(pairs j))(proj2(read_add env 7 8 2)(pairs k))).
 apply RelativeCardPairs.iff_read in h. rewrite !RelativeCardSets.renamed in h.
 rewrite (pair_indices op i j k),(source_indices op i j k),!read_ren.
 transitivity(reads(fun t=>env(cap t))(ordinary(atom op 0 1 2))).
 - apply RelativeRecovery.interpret_ext;intros[|[|t]];reflexivity.
 - rewrite h. apply(RelativeHLogic.ext B M _ 6).
   + apply full_nat_translation_scoped,(@sum_matrix_scoped _ 3 (atom_bounded op)(atom_wf op)(atom_scoped op)).
   + intros [|[|[|[|[|[|t]]]]]] lt;try lia;unfold target,dual,cap,index,env;cbn;f_equal;lia.
Qed.
End Install.
Print Assumptions subpair.
Print Assumptions coverage.
Print Assumptions atomic_row.
