(** Reuse the three successor laws also needed at shallow ordinals to
    construct the scalar comparison throughout the deep cut. *)
From Hw Require Import Theories Syntax Hilbert HFullNatGraphLaws.
From Pi1Limits Require GraphLaws RelativeAddComparison RelativeAddBounds RelativeCardGraphBase
 RelativeCardReadSingle RelativeCardReadActual RelativeSumForward SumArithmeticSeed
 RelativeSumLocal ZeroMarginLaws ZeroMarginRemoval DirectNumbers.
Unset Implicit Arguments.

Definition graphs
 (add:Provable TH hfg_add_successor_statement)(mul:Provable TH hfg_mul_successor_statement)
 (exp:Provable TH hfg_exp_successor_statement):RelativeCardReadSingle.uniform_graphs.
Proof.
 intros B M hm l r cl cr empty one apart.
 refine(GraphLaws.graphs B M hm l r cl cr apart _
  (GraphLaws.Build_recurrence_proofs (RelativeAddBounds.hilbert add)
    RelativeCardGraphBase.hilbert_mul_zero mul RelativeCardGraphBase.hilbert_exp_zero exp)).
 intros x y z nx ny nz.
 exact(RelativeAddComparison.addition B M hm add l r x y z cl cr apart nx ny nz).
Defined.

Definition both (atoms:SumArithmeticSeed.proofs)(rec:ZeroMarginLaws.certificate)
 (shallow:RelativeSumLocal.certificate)(two:bool):DirectNumbers.produces two.
Proof.
 pose(g:=graphs (ZeroMarginRemoval.open_law rec ZeroMarginLaws.addS)
  (ZeroMarginRemoval.open_law rec ZeroMarginLaws.mulS)
  (ZeroMarginRemoval.open_law rec ZeroMarginLaws.expS)).
 destruct two.
 - intros phi ok src;exact(existT _ 0 (RelativeSumForward.family g atoms rec shallow phi ok src)).
 - exact(RelativeCardReadActual.family g).
Defined.
Print Assumptions graphs.
Print Assumptions both.
