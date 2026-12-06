(** The middle register of the two-exponential pad belongs to the actual
    superexponential cut, for either choice of the outer guard. *)
From Hw Require Import Syntax Theories ArithmeticGraphs TraceFormulas SuperexponentialCut
 EAInterpretation EARelationalSemantics EARelationalModelLaws EARelationalRecurrences
 EANativeModelLaws EANativeOrder EANativePredecessor EANativeAddition EANativeCodingAlgebra
 EANativeTowerSemantics EASumAdditionLaws EASumSemantics EACutSumSemantics EADoubleCutDownward.
From Pi1Limits Require RankPadding.
From Pi1Reification Require Cuts.
Unset Implicit Arguments.

Section Bounds.
Context (M:ea_rel_structure) (classic:forall P:Prop, ~~P -> P) (hm:er_model M).
Let A:=er_model_algebra M hm.

Lemma twice_le p a q d (first:er_exponent M p a) (second:er_exponent M a q)
 (twice:er_addition M a a d) : er_order M d q.
Proof.
 destruct(ean_predecessor M classic hm a (ean_exponent_nonzero M classic hm p a first))
   as [t next].
 destruct(er_unary_total M A 1 t) as [b power].
 pose proof(ean_exponent_index_successor M classic hm t a b next power) as small.
 pose proof(proj1(er_exp_successor_iff M A (ean_model_base_laws M classic hm)
   t a b q next power) second) as bb.
 destruct(er_binary_total M A 0 a b) as [mid ab].
 apply(ean_order_transitive M classic hm d mid q).
 - exact(proj1(eas_add_order M classic hm a a d b mid twice ab) small).
 - exact(proj1(eas_add_order M classic hm b a mid b q
     (ean_add_commutative M classic hm a b mid ab) bb) small).
Qed.

Theorem middle two p a q (first:er_exponent M p a) (second:er_exponent M a q)
 (inside:eas_domain M (Cuts.domain two) q) : eas_domain M superexp_cut_template a.
Proof.
 destruct(er_binary_total M A 0 a a) as [d twice].
 pose proof(twice_le p a q d first second twice) as leq.
 assert (paid:eas_domain M (Cuts.domain two) d).
 { destruct two.
   - exact(ecd_initial_segment M classic hm d q leq inside).
   - exact(eas_superexp_downward M classic hm d q inside leq). }
 destruct(RankPadding.tower_on_half M classic hm two a d twice paid) as [v trace].
 apply(proj1(eas_superexp_value M A (fun _=>a) (Var 0) a (er_var_eval M A _ 0))).
 apply(proj2(ent_superexp_denote M classic hm (fun _=>a) (Var 0) a (er_var_eval M A _ 0))).
 now exists v.
Qed.
End Bounds.

Print Assumptions twice_le.
Print Assumptions middle.
