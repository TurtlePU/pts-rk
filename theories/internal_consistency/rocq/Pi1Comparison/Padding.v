(** Remove the cut predicate from an EA *proof obligation*.  The extra free
    inputs in the bounded matrix name the tower values (and, on 2S, halves).
    No totality axiom for the tower is used. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert RelationalInterpretation ArithmeticGraphs
 TraceFormulas SuperexponentialCut EAInterpretation HFiniteMarginSemantics HSetSemantics
 EARelationalSemantics EARelationalModelLaws EASumSemantics SumRelationalSemantics
 EANativeDivision EANativeCutSum EANativeTowerSemantics EAPredicateCut
 EAPredicateFinitePrefix EACutSumSemantics EAModelCompleteness.
From Pi1Reflection Require StandardPart Ordinary.
From Pi1Reification Require Cuts.
Unset Implicit Arguments.

Definition height two n i := if two:bool then n+n+i else i.
Definition witness two n i :=
 let tower := bounded_tower_formula (Var (height two n i)) (Var (n+i)) in
 if two then And (half_graph_formula (Var i) (Var (n+n+i))) tower else tower.
Fixpoint guard two n count p :=
 match count with 0 => p | S i => Imp (witness two n i) (guard two n i p) end.
Definition slots two n := if two:bool then n+n+n else n+n.
Definition matrix two n q := guard two n n (StandardPart.flat q).
Definition sentence two n q := hfm_prefix (slots two n) (matrix two n q).

Lemma matrix_bounded two n q (bp:bounded q) : bounded (matrix two n q).
Proof.
 unfold matrix. assert (B:forall k,bounded(guard two n k (StandardPart.flat q)));[|apply B]. induction k; simpl guard.
 - apply StandardPart.bounded_flat,bp.
 - constructor;[|assumption]. unfold witness;destruct two;
   auto using arithmetic_bounded_and,half_graph_formula_bounded,bounded_tower_formula_bounded.
Qed.

Lemma legal two n q (wf:formula_wf TPred q=true)(sc:scoped n q=true):
 formula_wf TEA(sentence two n q)=true /\ closed(sentence two n q)=true.
Proof.
 assert (parts:forall k,k<=n ->
  formula_wf TEA(guard two n k (StandardPart.flat q))=true /\
  scoped (slots two n)(guard two n k (StandardPart.flat q))=true).
 { induction k;intro fit;cbn [guard].
   - split;[apply StandardPart.language,wf|eapply scoped_mono;[|apply StandardPart.scope,sc]].
     unfold slots;destruct two;lia.
   - destruct (IHk ltac:(lia)) as [lang scope].
     cbn [formula_wf scoped];rewrite lang,scope,!andb_true_r.
     unfold witness,height,slots;destruct two;unfold And;cbn [formula_wf scoped];
     rewrite ?half_graph_formula_language,?bounded_tower_formula_language,
       ?half_graph_formula_scoped,?bounded_tower_formula_scoped;
     cbn [scoped_term];try reflexivity;try (apply Nat.ltb_lt;lia);auto. }
 unfold sentence,closed,matrix. destruct(parts n (Nat.le_refl n))as [lang scope].
 split;[assert(L:forall k,formula_wf TEA(hfm_prefix k (guard two n n (StandardPart.flat q)))=true) by (induction k;cbn [hfm_prefix formula_wf];auto); apply L|
 rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r;exact scope].
Qed.

Section Semantics.
Variable M : ea_rel_structure.
Variable classic : h_classical.
Variable hm : er_model M.
Let alg := er_model_algebra M hm.

Definition record_at two x z h :=
 if two:bool then ean_half_relation M x h /\ ent_bounded_tower M h z
 else ent_bounded_tower M x z.

Lemma records two n i rho :
 er_formula_denote M rho (witness two n i) <->
 record_at two (rho i) (rho(n+i)) (rho(n+n+i)).
Proof.
 unfold witness, height, record_at;destruct two.
 - rewrite (er_and_denote M classic), (ean_half_variables M classic alg).
   rewrite (ent_bounded_tower_denote M classic hm _ _ _ _ _
     (er_var_eval M alg _ _) (er_var_eval M alg _ _));reflexivity.
 - apply ent_bounded_tower_denote;auto using er_var_eval.
Qed.

Lemma member_records two x :
 eas_domain M (Cuts.domain two) x <-> exists z h, record_at two x z h.
Proof.
 assert (tower:forall a, eas_domain M superexp_cut_template a <-> exists z,ent_bounded_tower M a z).
 { intro a;exact (ent_superexp_denote M classic hm (fun _=>a) (Var 0) a (er_var_eval M alg _ 0)). }
 destruct two; unfold Cuts.domain,record_at.
 - rewrite (eanc_double_cut_denote M classic alg); split.
   + intros [h [half inside]]. destruct(proj1(tower h)inside)as [z trace];eauto.
   + intros [z [h [half trace]]];exists h;split;auto;apply tower;eauto.
 - rewrite tower;split;[intros [z trace];exists z,x;exact trace|intros [z [h trace]];now exists z].
Qed.

Lemma guard_meaning two n k p rho :
 er_formula_denote M rho (guard two n k p) <->
 ((forall i,i<k->record_at two (rho i)(rho(n+i))(rho(n+n+i))) -> er_formula_denote M rho p).
Proof.
 induction k;cbn [guard er_formula_denote];[firstorder lia|].
 rewrite records,IHk. split.
 - intros use all;apply use;[apply all;lia|intros;apply all;lia].
 - intros use last earlier;apply use;intros i fit;destruct(Nat.eq_dec i k);subst;auto;apply earlier;lia.
Qed.

Lemma all_prefix p k :
 (forall rho,er_formula_denote M rho (hfm_prefix k p)) <-> forall rho,er_formula_denote M rho p.
Proof.
 induction k;[reflexivity|]. rewrite <-IHk. cbn [hfm_prefix er_formula_denote];split.
 - intros all rho. specialize(all (fun i=>rho(S i)) (rho 0)).
   exact (proj1(er_formula_valuation_proper M alg _ (er_extend M (rho 0) (fun i=>rho(S i))) rho ltac:(intros [|i];apply er_eq_refl,alg)) all).
 - intros all rho x;apply all.
Qed.

Lemma same_slots n p rho tau (sc:scoped n p=true)(same:forall i,i<n->rho i=tau i):
 er_formula_denote M rho p <-> er_formula_denote M tau p.
Proof.
 pose(sub:=fun i=>if i<?n then Var i else zero).
 assert(eq:subst sub p=p).
 { transitivity(subst Var p);[|apply subst_id]. apply(subst_ext_scoped n);[|exact sc].
   intros i fit;unfold sub;now rewrite (proj2(Nat.ltb_lt _ _)fit). }
 destruct(er_zero_total M alg)as [z hz].
 pose(common:=fun i=>if i<?n then rho i else z).
 rewrite <-eq at 1 2. transitivity(er_formula_denote M common p);
 [|symmetry]; apply (er_formula_denote_subst M alg);intro i;unfold sub,common;
 destruct(i<?n)eqn:hit;try exact hz;try apply er_var_eval,alg.
 rewrite same by now apply Nat.ltb_lt. apply er_var_eval,alg.
Qed.

Lemma finite_selection {X:Type} (initial:X)(P:nat->X->Prop) n :
 (forall i,i<n->exists v,P i v)->exists f:nat->X,forall i,i<n->P i(f i).
Proof.
 induction n as [|k ih];intro choose;[exists(fun _=>initial);lia|].
 destruct(ih ltac:(intros;apply choose;lia))as [f earlier].
 destruct(choose k ltac:(lia))as [v last]. exists(fun i=>if Nat.eq_dec i k then v else f i).
 intros i fit;destruct(Nat.eq_dec i k);subst;auto;apply earlier;lia.
Qed.

Theorem padding_semantics two n q (bp:bounded q)(wf:formula_wf TPred q=true)(sc:scoped n q=true):
 (forall rho, er_formula_denote M rho (sentence two n q)) <->
 (forall rho, sum_rel_denote M (eas_domain M (Cuts.domain two)) rho (hfm_prefix n q)).
Proof.
 assert(down:epn_initial_segment M(eas_domain M(Cuts.domain two))).
 { destruct two;[apply Ordinary.downward_double|intros x y leq hy;apply (eas_superexp_downward M classic hm x y hy leq)];auto. }
 unfold sentence,matrix;rewrite all_prefix. split.
 - intros padded rho;apply(proj2(eapf_prefix_denote _ _ _ _ _));intros tau inside tail.
   apply(proj2(epn_bounded_absolute M _ q down bp wf n tau sc inside)).
   apply(proj1(StandardPart.model M alg q wf tau)).
   destruct (@finite_selection (er_carrier M * er_carrier M)%type (tau 0,tau 0)
     (fun i v=>record_at two (tau i)(fst v)(snd v)) n) as [f chosen].
   { intros i fit;destruct(proj1(member_records two _) (inside i fit)) as [z [h row]];exists(z,h);exact row. }
   pose(full:=fun j=>if j<?n then tau j else if j<?n+n then fst(f(j-n)) else snd(f(j-(n+n)))).
   assert(first:forall i,i<n->full i=tau i)by(intros;unfold full;now rewrite (proj2(Nat.ltb_lt _ _) H)).
   apply(proj1(same_slots n _ full tau (StandardPart.scope _ _ sc) first)).
   apply(proj1(guard_meaning _ _ _ _ _) (padded full)).
   intros i fit;rewrite first by exact fit;unfold full.
   repeat match goal with |- context[Nat.ltb ?a ?b] =>
     first [rewrite (proj2(Nat.ltb_lt a b) ltac:(lia))|rewrite (proj2(Nat.ltb_ge a b) ltac:(lia))] end.
   replace (n+i-n) with i by lia;replace (n+n+i-(n+n)) with i by lia;now apply chosen.
 - intros cut rho;apply(proj2(guard_meaning _ _ _ _ _));intro rows.
   assert(inside:forall i,i<n->eas_domain M(Cuts.domain two)(rho i)).
   { intros;apply member_records;eauto. }
   pose proof(proj1(eapf_prefix_denote _ _ _ _ _)(cut(fun i=>rho(n+i))) rho inside ltac:(reflexivity))as reading.
   apply(proj2(StandardPart.model M alg q wf rho)),(proj1(epn_bounded_absolute M _ q down bp wf n rho sc inside));exact reading.
Qed.
End Semantics.

Theorem provability (classic:h_classical) two n q (bp:bounded q)(wf:formula_wf TPred q=true)(sc:scoped n q=true):
 Provable TEA(Cuts.on_cut two (hfm_prefix n q)) <-> Provable TEA(sentence two n q).
Proof.
 pose(phi:=hfm_prefix n q).
 assert(lang:formula_wf TPred phi=true)by(apply (eq_trans(proj1(hfm_prefix_shape n q))wf)).
 assert(cls:closed phi=true)by(unfold closed,phi;rewrite (proj2(hfm_prefix_shape _ _) 0),Nat.add_0_r;exact sc).
 assert(dom:scoped 1 (Cuts.domain two)=true)by(destruct two;reflexivity).

 assert(folded:Cuts.on_cut two phi=translate(ea_arithmetic_interpretation(Cuts.domain two))phi)by(destruct two;reflexivity).
 fold phi;rewrite folded. destruct(legal two n q wf sc) as [langp clsp].
 split;intro proof.
 - apply(@ea_model_semantic_completeness classic);auto. intros M hm.
   apply(proj2(padding_semantics M classic hm two n q bp wf sc));intro rho.
   apply(proj1(eas_interpretation_denote M (er_model_algebra M hm) _ phi dom lang rho)).
   exact(er_provable_sound M classic hm _ proof rho).
 - apply(@ea_model_semantic_completeness classic).
   + apply ea_arithmetic_translate_language;[destruct two;reflexivity|exact lang].
   + apply translate_closed;[apply ea_arithmetic_interpretation_scoped,dom|exact cls].
   + intros M hm rho. apply(proj2(eas_interpretation_denote M (er_model_algebra M hm) _ phi dom lang rho)).
     apply(proj1(padding_semantics M classic hm two n q bp wf sc));exact(er_provable_sound M classic hm _ proof).
Qed.
Print Assumptions matrix_bounded.
Print Assumptions provability.
