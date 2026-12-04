(** Recover the rank's Natural row in the very checker of the formation.
    The original Tree address already contains both copies needed by the
    worst-case Natural address, one through its key and one in its judgment. *)
From Stdlib Require Import List Lia.
From SourceInduction Require OriginalPackets.
From ManuscriptArithmeticElaboration Require SourceGrade Classifier.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationGraph Require CutCodomain CutAppChildren.
From ManuscriptStandaloneWeak Require Lookup.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticNaturalHeadRecovery ArithmeticStructuralCallBounds
 ArithmeticBoundedQuantifierBlocks ArithmeticTypedSourceTreeViews ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticNumeralDeductions ArithmeticArgumentPruning ArithmeticInductionSyntax ArithmeticDiscreteOrder ArithmeticDomainSyntax ArithmeticSubstitutionComposition ArithmeticCallSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation row W R op xs := (fact R(Succ W)op xs).
Local Abbreviation sort := (unary TSort).
Lemma label G W R p j (raw:derives G(model W R(Succ W)))(tree:derives G(row W R Tree[p;j])):
 derives G(Le j p).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact(ArithmeticTypedSourceTreeViews.unpack_node _ _ _ _ _ raw tree)].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula].
 eapply right_equality;[eapply and_left;apply here|].
 apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound.
Qed.
Lemma fee G W R p d C s a (raw:derives G(model W R(Succ W)))(tree:derives G(row W R Tree[p;tj d C s(sort a)])):
 derives G(Le(invoke Natural[a;a])W).
Proof.
 pose(j:=tj d C s(sort a)).
 pose(field:=CutCodomain.payload _ _ _(snd(CutAppChildren.label_bound G d C s(sort a)j(reflexive _ _)))).
 pose(key:=transitive _ _ _ _ field(label _ _ _ _ _ raw tree)).
 eapply transitive;[|exact(ArithmeticDiscreteOrder.reflects _ _ _ (and_left _ _ _ tree))].
 apply ArithmeticStructuralCallBounds.pair_monotone;[apply ArithmeticNumeralDeductions.order;cbn;lia|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact key|].
 apply ArithmeticStructuralCallBounds.pair_monotone;[exact field|apply reflexive].
Qed.
Lemma value_ren W R a f : rename_formula f(SourceGrade.value W R a)=SourceGrade.value(rn f W)(rn f R)(rn f a).
Proof. rewrite <-ArithmeticDomainSyntax.variables_substitution,SourceGrade.value_sub,!ArithmeticSubstitutionComposition.term_variables;reflexivity. Qed.
Theorem from_tree G W R p d C s a (raw:derives G(model W R(Succ W)))(tree:derives G(row W R Tree[p;tj d C s(sort a)])):
 derives G(SourceGrade.value W R a).
Proof.
 pose(fits:=fee _ _ _ _ _ _ _ _ raw tree).
 eapply(OriginalPackets.at_model G(Workspace.price W));intros J f P m bound dst;rewrite value_ren.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ tree)as th;rewrite fact_rename in th;cbn [map]in th;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in th.
 pose(num:=SourceGrade.from_formation _ _ _ _ _ _ _ _ _ _ src dst (Lookup.scoped_room _ _)th).
 eapply(Classifier.with_value _ _ _ _ _ num);intros I g mg i decoding;rewrite value_ren.
 pose proof(mg _ src)as raw';pose proof(mg _ dst)as scratch;rewrite model_rename in raw',scratch.
 pose proof(mg _ (m _ fits))as cost;cbn [rename_formula]in cost;rewrite !ArithmeticCallSyntax.invoke_rename in cost.
 exact(SourceGrade.put _ _ _ _ i (ArithmeticNaturalHeadRecovery.bounded _ _ _ _ _ _ _ _ scratch raw' cost decoding (reflexive _ _))).
Qed.
Print Assumptions from_tree.
