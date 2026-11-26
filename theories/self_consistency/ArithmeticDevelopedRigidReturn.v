From Stdlib Require Import Lists.List.
(** If the physical callee body returned before beta has an application,
    product, or sort at its root, its active substitution cannot return
    an abstraction. The same holds for any two non-abstraction sources. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram
 ArithmeticTreeCodes ArithmeticSourceModelWitnesses ArithmeticTreeDeductions ArithmeticArgumentPruning ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticOccurrenceRouteAlternatives
 ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyChoice ArithmeticOccurrenceCopyDescent ArithmeticUniformSweepBetaSource ArithmeticUniformContractumSupply
 ArithmeticFusedOccurrenceCopyBetaEdge ArithmeticDevelopedReturnCases ArithmeticDevelopedReturnPrices.
Module ArithmeticDevelopedRigidReturn.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation picked:=ArithmeticFusedOccurrenceCopyChoice.picked.
Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models. Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation work:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation compare:=ArithmeticDevelopedReturnPrices.compares.
Definition not_lambda G tag x t (ne:tag_number tag<>tag_number TLam)(eq:derives G(Eq t(unary tag x))):derives G(Not(shape true t)).
Proof.
 apply imp_intro;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|apply here];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?A::?H) _ =>pose(proj:=here H A);pose(m:=ArithmeticSourceModelWitnesses.under_block 2 (shape true t::G)t A)end.
 pose proof(m _ (under _ _ _ eq))as e;cbn [rename_formula]in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 eapply ArithmeticTreeDeductions.unary_distinct;[exact ne|eapply transitivity;[apply symmetry;exact e|exact proj]].
Defined.
Definition not_picked G cb k tag x t (ne:tag_number tag<>tag_number TVar)(eq:derives G(Eq t(unary tag x))):derives G(Not(picked cb k t)).
Proof.
 apply imp_intro;eapply(ArithmeticOccurrenceRouteAlternatives.open_branch ArithmeticFusedOccurrenceCopyChoice.language _ true cb k t Zero Zero Zero);[apply here|].
 intros J f s m bounds name0;pose proof(m _ (under _ _ _ eq))as e;cbn [rename_formula]in e;rewrite ArithmeticArgumentPruning.unary_rename in e.
 eapply ArithmeticTreeDeductions.unary_distinct;[exact ne|eapply transitivity;[apply symmetry;exact e|exact(and_left _ _ _ name0)]].
Defined.
Definition neutral G cb k x l t b u a (M:derives G(models cb))(cp:derives G(move cb k x l t b u a))(body:derives G(Not(shape true t)))
 (other:derives G(Or(Not(picked cb k t))(Not(shape true x)))):derives G(Not(shape true u)).
Proof.
 apply imp_intro;pose(choice:=ArithmeticFusedOccurrenceCopyChoice.classify _ cb k x l t b u a(under _ _ _ M)(under _ _ _ cp)(here _ _)).
 eapply or_elim;[exact choice|eapply imp_elim;[do 2 apply under;exact body|apply here]|].
 pose(data0:=here (shape true u::G) (And(picked cb k t)(And(shape true x)(And(Eq u x)(Eq a l))))).
 eapply or_elim;[do 2 apply under;exact other|eapply imp_elim;[apply here|apply under;exact(and_left _ _ _ data0)]|eapply imp_elim;[apply here|apply under;exact(and_left _ _ _ (and_right _ _ _ data0))]].
Defined.
Theorem at_copy G Q p s r old d L C a h tag x (na:tag_number tag<>tag_number TLam)(nv:tag_number tag<>tag_number TVar)
 (F:frame G p old s d r L)(cp:derives G(cert(work p s r d)C a h))(eq:derives G(Eq(r 3)(unary tag x))):
 compare G Q p d(s 1)(ArithmeticUniformSweepBetaSource.app s)(ArithmeticUniformSweepBetaSource.label s)(r 9)a(s 10).
Proof.
 pose(receipt:=ArithmeticFusedOccurrenceCopyBetaEdge.inner G p d old s r L C a h F cp).
 eapply ArithmeticDevelopedReturnCases.nonlambda;eapply neutral;[exact(and_left _ _ _ receipt)|exact(and_right _ _ _ receipt)|exact(not_lambda G tag x(r 3)na eq)|apply or_left;eapply not_picked;[exact nv|exact eq]].
Qed.
End ArithmeticDevelopedRigidReturn.
Print Assumptions ArithmeticDevelopedRigidReturn.at_copy.
