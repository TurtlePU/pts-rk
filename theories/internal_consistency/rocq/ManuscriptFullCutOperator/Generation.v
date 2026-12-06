(** Measured product generation from a genuine original typing proof.
    Conversion may occur arbitrarily many times outside the product. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require Search ProductRows Peel LiteralProduct.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction
 ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticTreeDeductions
 ArithmeticCheckerRules ArithmeticCallSyntax ArithmeticCallBounds ArithmeticBinaryConstructors ArithmeticInductionSyntax.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticSourceTreeInduction.ArithmeticSourceTreeInduction ArithmeticSourcePremiseInduction.ArithmeticSourcePremiseInduction.
From ManuscriptFullCutOperator Require Witness Search Peel Literal.
Local Abbreviation rn:=rename_term.
Definition ambient:=Depth.model(Var 2)(Var 3).
Lemma ambient_at G e (a:assumptions G ambient e):derives G(Depth.model(e 2)(e 3)).
Proof. unfold assumptions,ambient in a;rewrite Depth.model_sub in a;exact a. Qed.
Lemma other_j G e c tag x (bad:tag_number tag<>tag_number CVar):derives G(Search.task e c(unary tag x)).
Proof. apply Search.publish;intros J f T h m eqj cap dep;apply false_elim.
 rewrite ArithmeticArgumentPruning.unary_rename in eqj;exact(ArithmeticTreeDeductions.unary_distinct _ _ _ _ _ bad eqj). Qed.
Lemma other_subject G e c d D tag x A (bad:tag_number tag<>tag_number TPi):
 derives G(Search.task e c(tj d D(unary tag x)A)).
Proof. apply Search.publish;intros J f T h m eqj cap dep;apply false_elim.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticArgumentPruning.unary_rename in eqj.
 exact(ArithmeticTreeDeductions.unary_distinct _ _ _ _ _ bad
 (fst(snd(snd(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eqj))))). Qed.
Local Ltac start:=intros G e c cs funds raw root src ls tests guards hist kids;rewrite Search.at_proof.
Local Ltac refuse:=start;first[apply other_j;discriminate|apply other_subject;discriminate].
Local Ltac at_site cl:=
 intros G e c cs funds raw root src ls tests guards hist kids;rewrite Search.at_proof;cbn[judgment subgoals rule_code]in root,ls|-*;
 pose(D:=ambient_at _ _ funds);
 apply Search.publish;intros J f T h move label cap dep;
 pose proof(move _ raw)as R;unfold certificate in R;rewrite model_rename in R;
 pose proof(move _ D)as M;rewrite Depth.model_ren in M;
 pose proof(move _ root)as shape;cbn[rename_formula]in shape;rewrite !ArithmeticCallSyntax.pair_rename in shape;
 pose proof(move _ ls)as rows;rewrite fact_rename in rows;cbn[map]in rows;
 rewrite ArithmeticTypedSourceApplicationRules.codes_rename in rows;cbn[map]in rows;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename,?ArithmeticTypedSourceApplicationRules.ej_rename,
 ?ArithmeticBinaryConstructors.binary_rename,?ArithmeticArgumentPruning.unary_rename in rows,shape,label;
 try (rewrite !ArithmeticTypedSourceTreeViews.tj_rename in rows);
 repeat rewrite ArithmeticBinaryConstructors.binary_rename in rows;
 repeat rewrite ArithmeticArgumentPruning.unary_rename in rows.
Local Ltac get x:=first[exact x|exact(and_left _ _ _ x)|let t:=constr:(and_right _ _ _ x)in get t].
Local Opaque Search.task Search.invariant Witness.parts result pair_term.
Theorem rules:rule_cases_with_prior Search.invariant ambient.
Proof.
 unfold rule_cases_with_prior;cbn[ArithmeticCheckerRules.rules cases_with_prior all_layouts fst snd].
 repeat lazymatch goal with |- (_ * _)%type=>split end;try exact tt.
 9-16:start;apply other_j;discriminate.
 1-2:start;apply other_j;discriminate.
 4-5:start;apply other_subject;discriminate.
 1-2:start;apply other_subject;discriminate.
 - at_site ArithmeticCheckerRules.rule_product.
   pose(z:=fun i=>rn f(Var i)).
   eapply(Literal.collect J (act f e) z _ _ _ _ T R M shape rows dep);[| |exact cap|exact label].
   all:cbn[ArithmeticCheckerRules.rule_product make ArithmeticClauseInvariant.values ArithmeticHornProofs.premises map
    ArithmeticClauseInvariant.formulas]in guards;repeat rewrite ArithmeticHornInstanceSyntax.predicate_inst in guards.
   all:unfold LiteralProduct.numbers,Literal.remaining;cbn[facts];repeat split;try exact tt.
   all:first[
    let take_row name args:=let old:=fresh in let moved:=fresh in
      assert(old:derives G(fact(e 1)(Succ(e 0))name args))by get guards;
      pose proof(move _ old)as moved;rewrite fact_rename in moved;exact moved in
    first[take_row Natural [Var 0;Var 2]|take_row Natural [Var 3;Succ(Var 2)]|
     take_row Natural [Var 6;Var 8]|take_row Natural [Var 7;Var 9]|take_row Context [Var 2;Var 1]|
     take_row Scope [Var 2;Var 4]|take_row Scope [Succ(Var 2);Var 5]|
     take_row Maximum [Succ(Var 8);Var 9;Var 10]|take_row Natural [Var 11;Var 10]]].
 - at_site ArithmeticCheckerRules.rule_conversion.
   pose proof(move _ hist)as past;rewrite ArithmeticInductionSyntax.before_rename,property_rename in past.
   exact(Peel.conversion J (act f e) _ _ _ _ _ _ _ _ (rn f(Var 7)) T h R M shape rows dep cap label past).
Qed.
Theorem from_tree G e c T h (raw:certificate G e)(D:derives G(Depth.model(e 2)(e 3)))
 (row:derives G(source e c(ProductRows.goal e T)))(depth:derives G(Depth.tree(e 2)(e 3)c h))
 (limit:derives G(Le h(e 8))):derives G(Witness.parts e).
Proof.
 assert(a:assumptions G ambient e)by(unfold assumptions,ambient;rewrite Depth.model_sub;exact D).
 pose proof(tree_with_prior G Search.invariant ambient e c _ Search.bounded_invariant rules a raw row)as property;
 rewrite Search.at_proof in property;exact(Search.read _ _ _ _ _ _ property row(eq_reflexivity _ _)limit depth).
Qed.
Print Assumptions from_tree.
