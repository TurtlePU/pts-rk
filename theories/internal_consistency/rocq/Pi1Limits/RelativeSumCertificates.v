(** Classical H-model completeness is used once for a fixed finite set
    of original-H sentences. Their relative installation is separate. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetSemantics HSetoidSemantics HSetoidFacts
 HFullNatGraphs HFullNatGraphLaws HSmallDomain HFiniteMarginSemantics HSumTransfer
 HFullNatSubpairs HNativeFullNatSuppliers HFullNatSumAgreement HModelCompleteness.
From Pi1Limits Require Import RelativeSumLocal.
Unset Implicit Arguments.

Section Models.
Variable classic:h_classical.
Variable M:h_setoid_structure.
Variable hm:hs_model M.
Local Abbreviation reads := (hs_formula_denote M).
Local Abbreviation ext := (hs_extend M).
Local Abbreviation add := (hfg_add M).
Lemma read_order v i j:reads v (leO i j) <-> hst_le M (v i)(v j).
Proof. apply hss_denote_or,classic. Qed.
Lemma read_add v i j k:reads v(addO i j k) <-> add(v i)(v j)(v k).
Proof. apply hfg_add_formula_denote. Qed.
Lemma raw op v : (forall i,i<3->reads v(triple i)) ->
 reads v (Iff (ren cap(ordinary(atom op 0 1 2)))(ren target(ordinary(SumInterpretation.sum_matrix(atom op 0 1 2))))).
Proof.
 intros rows. apply(proj2(hss_denote_iff M classic _ _ _)).
 rewrite !hs_formula_denote_ren. unfold ordinary.
 change (reads (fun i=>v(cap i))(RelationalInterpretation.translate(hsd_interpretation 0)(atom op 0 1 2)) <->
    reads(fun i=>v(target i))(RelationalInterpretation.translate(hsd_interpretation 0)(SumInterpretation.sum_matrix(atom op 0 1 2)))).
 rewrite !(hsd_nat_translation_denote M classic hm).
 apply(hfs_natural_atomic_agreement M classic hm (hn_full_nat_add_laws classic)
   (hn_full_nat_mul_laws classic)(hn_full_nat_exp_laws classic));[destruct op;reflexivity|apply atom_wf|].
 intro i. unfold target;rewrite even,odd.
 assert(bound:cap i<3)by(destruct i as[|[|i]];cbn [cap index];lia).
 pose proof(proj1(hfg_add_formula_denote M v (Var(3+2*cap i))(Var(4+2*cap i))(Var(cap i)))
    (rows(cap i)bound))as row.
 change (add (v(3+2*cap i))(v(4+2*cap i))(v(cap i)))in row.
 destruct(hfg_add_naturals M classic hm _ _ _ row)as[na [nb nc]].
 replace(3+S(2*cap i))with(4+2*cap i)by lia;auto.
Qed.
Lemma atoms op v:reads v(sentence op).
Proof.
 intros k j i h g f c b a. set(w:=ext a(ext b(ext c(ext f(ext g(ext h(ext i(ext j(ext k v))))))))).
 change(reads w(body op)). intros first second third. apply raw.
 intros[|[|[|u]]] lt;try lia;assumption.
Qed.
Lemma exists_law v:reads v subpairs.
Proof.
 intros y x c b a. pose(w:=ext a(ext b(ext c(ext x(ext y v))))).
 change(reads w(Imp(addO 0 1 2)(Imp(leO 3 0)(Imp(leO 4 1)(Ex(And(leO 0 3)(addO 4 5 0))))))).
 intros parent left right. apply read_add in parent;apply read_order in left;apply read_order in right.
 destruct(hfs_subpair_exists M classic hm (hn_full_nat_add_laws classic) a b c x y parent left right)as[z [low row]].
 apply(proj2(hss_denote_ex M classic _ _));exists z.
 rewrite(hss_denote_and M classic),read_order,read_add;exact(conj low row).
Qed.
Lemma coverage_law v:reads v covering.
Proof.
 intros x c b a. pose(w:=ext a(ext b(ext c(ext x v)))).
 change(reads w(Imp(addO 0 1 2)(Imp(leO 3 2)(Ex(Ex(And(leO 1 2)(And(leO 0 3)(addO 1 0 5)))))))).
 intros parent low;apply read_add in parent;apply read_order in low.
 destruct(hfs_subpair_coverage M classic hm (hn_full_nat_add_laws classic) a b c x parent low)
   as[u [z [ua [zb row]]]].
 apply(proj2(hss_denote_ex M classic _ _));exists u;apply(proj2(hss_denote_ex M classic _ _));exists z.
 rewrite !(hss_denote_and M classic),!read_order,read_add;exact(conj ua(conj zb row)).
Qed.
End Models.

Theorem classical_certificate (classic:h_classical):certificate.
Proof.
 constructor.
 - intro op;apply(@h_model_semantic_completeness classic _ (language op)(scope op));intros M hm v;exact(atoms classic M hm op v).
 - apply(@h_model_semantic_completeness classic _ (eq_refl:formula_wf TH subpairs=true)
     (eq_refl:closed subpairs=true));intros M hm v;exact(exists_law classic M hm v).
 - apply(@h_model_semantic_completeness classic _ (eq_refl:formula_wf TH covering=true)
     (eq_refl:closed covering=true));intros M hm v;exact(coverage_law classic M hm v).
Qed.
Print Assumptions classical_certificate.
