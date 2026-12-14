(** Seven ordinary EA sentences about the fixed bounded SUM formulas.
    Each has nine number variables: three sums followed by their six parts.
    Inputs may be nonstandard and the sums need not belong to S. *)
From Stdlib Require Import Arith.PeanoNat Bool.Bool Lia.
From Hw Require Import Theories Syntax Hilbert RelationalInterpretation EAInterpretation
 SuperexponentialCut HFiniteMarginSemantics SumInterpretation HSetSemantics
 EARelationalSemantics EARelationalModelLaws EARelationalValueHelpers EANativeModelLaws
 EAModelCompleteness EASumSemantics EASumTransfer EACutSumSemantics.
From Pi1Limits Require Import RelativeSumLocal.
Unset Implicit Arguments.

Definition piece i := superexp_cut_formula (Var i).
Definition sum_row i := Eq(Fn2 0(Var(3+2*i))(Var(4+2*i)))(Var i).
Definition comparison op := Iff (ren cap (ea_double_superexp_translation(atom op 0 1 2)))
 (ren target (ea_superexp_translation(sum_matrix(atom op 0 1 2)))).
Definition formula_at op := hfm_prefix 9
 (Imp(piece 3)(Imp(piece 4)(Imp(piece 5)(Imp(piece 6)(Imp(piece 7)(Imp(piece 8)
  (Imp(sum_row 0)(Imp(sum_row 1)(Imp(sum_row 2)(comparison op)))))))))).
Definition proofs := forall op,Provable TEA(formula_at op).

Local Opaque ea_double_superexp_translation ea_superexp_translation superexp_cut_formula.
Lemma language op:formula_wf TEA(formula_at op)=true.
Proof.
 unfold formula_at,comparison,Iff,And,piece;cbn [hfm_prefix formula_wf].
 rewrite !formula_wf_ren,!superexp_cut_formula_language by reflexivity.
 rewrite (ea_double_superexp_translation_language _ (atom_wf op)),
    (ea_superexp_translation_language _ (proj1(proj1(delta0b_correct TPred _) (sum_matrix_delta0 _))));reflexivity.
Qed.
Lemma scope op:closed(formula_at op)=true.
Proof.
 assert(ls:scoped 3(ea_double_superexp_translation(atom op 0 1 2))=true)
   by(apply ea_double_superexp_translation_scoped,atom_scoped).
 assert(rs:scoped 6(ea_superexp_translation(sum_matrix(atom op 0 1 2)))=true).
 { apply ea_superexp_translation_scoped,(@sum_matrix_scoped _ 3 (atom_bounded op)(atom_wf op)(atom_scoped op)). }
 assert(a:scoped 9(ren cap(ea_double_superexp_translation(atom op 0 1 2)))=true).
 { eapply scoped_ren;[|exact ls]. intros[|[|i]] hi;cbn [cap index];lia. }
 assert(b:scoped 9(ren target(ea_superexp_translation(sum_matrix(atom op 0 1 2))))=true).
 { eapply scoped_ren;[|exact rs]. intros[|[|[|[|[|[|i]]]]]] hi;try lia;vm_compute;lia. }
 unfold formula_at,comparison,Iff,And,closed,piece;cbn [hfm_prefix scoped].
 rewrite a,b,!superexp_cut_formula_scoped by reflexivity;reflexivity.
Qed.

Theorem classical_proofs (classic:h_classical):proofs.
Proof.
 intro op;apply(@ea_model_semantic_completeness classic _ (language op)(scope op)).
 intros M hm env v8 v7 v6 v5 v4 v3 v2 v1 v0.
 pose(v:=er_extend M v0(er_extend M v1(er_extend M v2(er_extend M v3(er_extend M v4
   (er_extend M v5(er_extend M v6(er_extend M v7(er_extend M v8 env))))))))).
 intros h3 h4 h5 h6 h7 h8 p0 p1 p2.
 change(er_formula_denote M v (comparison op)).
 pose(A:=er_model_algebra M hm).
 assert(cut:forall i,3<=i<9 ->eas_domain M superexp_cut_template (v i)).
 { intros i hi;apply(proj1(eas_superexp_value M A v (Var i)(v i)(er_eq_refl M A _))).
   destruct i as[|[|[|[|[|[|[|[|[|i]]]]]]]]];try lia;assumption. }
 assert(sums:forall i,i<3->er_binary M 0(v(3+2*i))(v(4+2*i))(v i)).
 { intros i hi;apply(proj1(eas_predicate_binary M A v 0 (3+2*i)(4+2*i)i)).
   destruct i as[|[|[|i]]];try assumption;lia. }
 unfold comparison;apply(proj2(er_iff_denote M classic _ _ _)).
 rewrite !(er_formula_denote_ren M A).
 rewrite (eas_interpretation_denote M A double_superexp_cut_template _ (double_superexp_cut_scoped 1(Var 0)eq_refl)(atom_wf op)),
  (eas_interpretation_denote M A superexp_cut_template _ (superexp_cut_formula_scoped 1(Var 0)eq_refl)
    (proj1(proj1(delta0b_correct TPred _)(sum_matrix_delta0 _)))).
 apply(eas_actual_atomic_agreement M classic hm (ean_model_base_laws M classic hm) _ _
   (eas_superexp_downward M classic hm));[destruct op;reflexivity|apply atom_wf|].
 intro i;unfold target;rewrite even,odd.
 assert(hi:cap i<3)by(destruct i as[|[|i]];cbn[cap index];lia).
 replace(3+S(2*cap i))with(4+2*cap i)by lia;split;[apply cut;lia|split;[apply cut;lia|apply sums,hi]].
Qed.
Print Assumptions classical_proofs.
