(** Expose the original operand and the measured family selected by the
    operator's regularity induction hypothesis. The cut price is paid by
    the application code, even when the chosen family proof exceeds it. *)
From Stdlib Require Import List Lia.
From ManuscriptFormationGraph Require MeasuredRow Children ProductRows ProductGeneration.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationHeight Require Depth DepthView Original.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptArithmeticDecoration Require TagInductionChildren RuleStorage.
From PTSrk.SelfConsistency Require Import ArithmeticDomainSyntax ArithmeticTypedSourceApplicationRules ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors
 ArithmeticArgumentPruning ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticSourceModelWitnesses ArithmeticCallBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation U:=(unary TSort).
From ManuscriptFullCutOperator Require Witness Generation.
From ManuscriptFormationGraph Require Application CutCodomain RuleGraph.
From ManuscriptFundedEntrance Require Original.
From PTSrk.SelfConsistency Require Import ArithmeticHornInstanceSyntax ArithmeticCheckerRules ArithmeticNaturalFunctionality.
Local Abbreviation env_for:=ManuscriptFormationGraph.Application.env_for.
Theorem family G Q S V H d D A B p g (raw:derives G(model Q S(Succ Q)))(height:derives G(Depth.model V H))
 (op:derives G(MeasuredRow.pack Q S V H(tj d D(pi A B)(U g))p)):
 derives G(Witness.parts(env_for Q S V H d D A B p)).
Proof.
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ op);intros J f tree k m src dep cap;rewrite Witness.parts_ren.
 rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in src.
 pose proof(m _ raw)as dst;rewrite model_rename in dst;pose proof(m _ height)as dim;rewrite Depth.model_ren in dim.
 eapply(Generation.from_tree J (act f(env_for Q S V H d D A B p)) tree (U(rn f g))k dst dim src dep cap).
Qed.
(** Registers of the physical product after identifying its depth, context
    and component terms with those in the application. *)
Definition registers (a w:env) i := nth i[a 0;a 1;w 1;w 0;a 4;a 5;w 2;w 3;w 4;w 5;w 8;w 9]Zero.
Definition frame W R V H (a t:env):=env_for W R V H(a 0)(a 1)(a 4)(a 5)(t 7).
Record data G W R V H c T (a t w:env) h:Type:=Rows {
 guard:derives G(RuleGraph.guard W R RuleGraph.application a);
 product:derives G(RuleGraph.guard W R RuleGraph.product(registers a w));
 operator:derives G(rr W R Tree[t 7;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]);
 operand:derives G(rr W R Tree[t 8;tj(a 0)(a 1)(a 7)(a 4)]);
 domain:derives G(rr W R Tree[w 6;tj(a 0)(a 1)(a 4)(U(w 2))]);
 body:derives G(rr W R Tree[w 7;tj(w 0)(binary GExtend(a 1)(a 4))(a 5)(U(w 3))]);
 measured:derives G(Depth.tree V H(w 7)h);
 shorter:derives G(Le(Succ h)(t 7));
 payment:derives G(Le(CutCodomain.root_cost(t 8)h)c);
 cut:derives G(rr W R Substitute[Zero;a 7;a 5;T]);
 number:derives G(rr W R Natural[a 0;w 1]);
 successor:derives G(rr W R Natural[w 0;Succ(w 1)]);
 grade:derives G(rr W R Natural[w 3;w 5])
}.
Local Ltac part h:=first[exact h|exact(and_left _ _ _ h)|let r:=constr:(and_right _ _ _ h)in part r].
Lemma product_guard G W R V H a t w (parts:derives G(Witness.data(frame W R V H a t)w)):
 derives G(RuleGraph.guard W R RuleGraph.product(registers a w)).
Proof.
 pose(orig:=and_left _ _ _ parts);pose(extra:=and_right _ _ _ parts).
 unfold RuleGraph.guard;cbn[RuleGraph.cl RuleGraph.rank nth ArithmeticCheckerRules.rules
 ArithmeticCheckerRules.rule_product make ArithmeticHornProofs.premises ArithmeticClauseInvariant.values map ArithmeticClauseInvariant.formulas].
 rewrite !ArithmeticHornInstanceSyntax.predicate_inst,!ArithmeticCallSyntax.invoke_subst.
 repeat first[part orig|part extra|apply and_intro|apply eq_reflexivity].
Qed.
Definition write G W R V H c T a t w h
 (old:derives G(RuleGraph.guard W R RuleGraph.application a))
 (op:derives G(rr W R Tree[t 7;tj(a 0)(a 1)(a 6)(pi(a 4)(a 5))]))
 (arg:derives G(rr W R Tree[t 8;tj(a 0)(a 1)(a 7)(a 4)]))
 (sub:derives G(rr W R Substitute[Zero;a 7;a 5;T]))
 (parts:derives G(Witness.data(frame W R V H a t)w))
 (ht:derives G(Depth.tree V H(w 7)h))(small:derives G(Le(Succ h)(t 7)))
 (shape:derives G(Eq(RuleGraph.digit RuleGraph.application a[t 7;t 8])c)):
 data G W R V H c T a t w h.
Proof.
 pose(orig:=and_left _ _ _ parts).
 constructor;first[exact old|exact(product_guard _ _ _ _ _ _ _ _ parts)|exact op|exact arg|
 part orig|exact sub|exact ht|exact small|idtac].
 eapply transitive;[apply CutCodomain.fee|];eapply right_equality;[exact shape|].
 eapply(Recurrence.two _ _ _ [t 7;t 8] 1 0 _ _ _ _ eq_refl eq_refl);[apply reflexive|].
 exact(ArithmeticCallBounds.forget_successor _ _ _ small).
Qed.
Print Assumptions write.
