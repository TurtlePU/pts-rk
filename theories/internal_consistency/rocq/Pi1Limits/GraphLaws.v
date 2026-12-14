(** Assemble the three published arithmetic graphs using addition agreement
    and five fixed Hilbert deductions, independently of the input sentence. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From Hw Require Import Theories Syntax Hilbert HSetoidSemantics HFullNatGraphs HFullNatGraphLaws.
From Pi1Limits Require RelativeDomain RelativeHLogic RelativeRecovery RelativeCardCore
 RelativeCardOrdinals RelativeCardReadAtoms RelativeCardReadSingle RelativeCardReadActual
 RelativeSumMargin GraphIteration GraphRecursions GraphComparison DirectNumbers.
Unset Implicit Arguments.

Record recurrence_proofs : Prop := {
 add_bound : Provable TH hfg_add_bounds_statement;
 mul_zero : Provable TH hfg_mul_zero_statement;
 mul_next : Provable TH hfg_mul_successor_statement;
 exp_zero : Provable TH hfg_exp_zero_statement;
 exp_next : Provable TH hfg_exp_successor_statement
}.

Section Model.
Variable B:Prop.
Variable M:h_setoid_structure.
Variable hm:RelativeRecovery.laws B M.
Variables l r:hs_carrier M.
Variables (cl:RelativeCardCore.core B M l)(cr:RelativeCardCore.core B M r)
 (apart:RelativeHLogic.eqv B M l r->B).
Local Abbreviation N:=(RelativeCardOrdinals.natural_core B M).
Definition add_agrees := forall x y z,N x->N y->N z->
 (RelativeSumMargin.addition B M x y z <-> RelativeCardReadAtoms.binary_result B M l r 0 x y z).

Theorem graphs (add:add_agrees)(rec:recurrence_proofs):RelativeCardReadAtoms.graphs B M l r.
Proof.
 destruct rec as [bound mz ms ez es].
 constructor;intros v na nb.
 - pose proof(GraphComparison.agrees B M hm l r cl cr apart add true
       (v 0)(v 0)(v 1) na na nb bound ez es)as compare.
   refine(iff_trans _ compare);apply(RelativeHLogic.ext B M _ 2 h_full_nat_exp_template_scoped).
   intros[|[|i]] hi;try reflexivity;lia.
 - intro nc; refine(iff_trans _ (add (v 0)(v 1)(v 2)na nb nc)).
   apply(RelativeHLogic.ext B M _ 3 h_full_nat_add_template_scoped).
   intros[|[|[|i]]] hi;try reflexivity;lia.
 - intro nc; pose proof(GraphComparison.agrees B M hm l r cl cr apart add false
        (v 0)(v 1)(v 2)na nb nc bound mz ms)as compare.
   refine(iff_trans _ compare);apply(RelativeHLogic.ext B M _ 3 h_full_nat_mul_template_scoped).
   intros[|[|[|i]]] hi;try reflexivity;lia.
Qed.
End Model.

Theorem forward (rec:recurrence_proofs)
 (addition:forall B M, RelativeRecovery.laws B M -> forall l r,
    RelativeCardCore.core B M l -> RelativeCardCore.core B M r ->
    RelativeCardOrdinals.empty_set B M l ->
    (forall x,RelativeHLogic.member B M x r <-> RelativeHLogic.eqv B M x l) ->
    (RelativeHLogic.eqv B M l r -> B) -> add_agrees B M l r):
 DirectNumbers.produces false.
Proof.
 intros phi legal ea;refine(RelativeCardReadActual.family _ phi legal ea).
 intros B M hm l r cl cr zero one apart.
 exact(graphs B M hm l r cl cr apart (addition B M hm l r cl cr zero one apart)rec).
Defined.
Print Assumptions graphs.
Print Assumptions forward.
