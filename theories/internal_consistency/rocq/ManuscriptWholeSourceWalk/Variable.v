(** Recover the regularity of an arbitrary variable from the source occurrence's
    own binary digit and telescope. *)
From SourceInduction Require Import Assembler.
From ManuscriptMeasuredRules Require Generic Propagation Classifier.
From ManuscriptFormationEquality Require Joint.
From ManuscriptFormationGraph Require RuleGraph.
From ManuscriptLookupInduction Require Walk.
From ManuscriptTraceRegularity Require ApplicationCase.
From ManuscriptSourceTyping Require VariableLift.
From PTSrk.SelfConsistency Require Import ArithmeticTreeDeductions ArithmeticTypedSourceTreeViews.
Import ArithmeticClauseFormula.ArithmeticClauseFormula ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticSourceModelWitnesses.ArithmeticSourceModelWitnesses ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rich:=Classifier.joint.
Local Abbreviation var:=RuleGraph.variable.

Lemma digit_bound G e i z (f:derives G(frame e))(top:derives G(Le i(e 2)))
 (at_i:derives G(ArithmeticBoundedDigits.digitF(e 5)(e 4)i z)):derives G(Le z(e 3)).
Proof.
 exact(and_left _ _ _(ArithmeticTowerRowSyntax.node_value _ _ _ _ _ _
   (ArithmeticTowerRowSyntax.segment_node _ _ _ _ _ _ (and_left _ _ _ f)top)at_i)).
Qed.

Theorem dispatch:local_with_prior(template 814 rich)ambient (RuleGraph.cl var)(RuleGraph.shape var).
Proof.
 intros G e c cs A M E T C tests guard past children.
 unfold assumptions,ambient in A;rewrite frame_sub in A.
 rewrite template_exact;apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?H::?B) _ =>pose(mv:=under_block 4 G(ceiling e)H);pose(req:=here B H)end.
 set(f:=fun i=>4+i);set(env:=acted f e).
 moved mv M MM. moved mv A AA.
 pose proof(mv _ T)as old;rewrite source_rename in old.
 let J := type of req in lazymatch J with derives ?K _ =>change(derives K (fact(env 1)(Succ(env 0)) Tree[up 4 c;tj(Var 4)(Var 5)(unary TVar(Var 8))(Var 10)]))in old end.
 rewrite <-Generic.initial in guard.
 pose(lookup:=and_right _ _ _(VariableLift.lookup_inputs G (e 0)(e 1) Var guard)).
 pose proof(mv _ lookup)as hit;rewrite fact_rename in hit.
 pose(top:=and_left _ _ _(and_right _ _ _(and_right _ _ _ req))).
 pose(dig:=and_right _ _ _(and_right _ _ _(and_right _ _ _ req))).
 pose(sel:=Walk.at_typing_request _ env (up 4 c)(Var 4)(Var 5)(unary TVar(Var 8))(Var 10)
   (Var 3)(Var 2)(Var 1)(Var 0)(Var 9)(Var 10)MM AA old req(digit_bound _ env _ _ AA top dig)hit).
 apply Propagation.at_typing;rewrite Joint.components;apply and_intro.
 - exact(ApplicationCase.typing _ _ _ _ _ _ _ sel).
 - apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,false_elim.
   eapply(ArithmeticTreeDeductions.unary_distinct _ CVar ERefl);[discriminate|apply here].
Qed.
Print Assumptions dispatch.
