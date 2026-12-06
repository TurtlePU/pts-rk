(** The measured formation of the operator's product may itself end in
    conversion. Open its physical codomain and align the successor depth
    with the independent formation before entering the substitution. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCallSyntax ArithmeticTypedSourceTreeViews
 ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses ArithmeticClauseInvariant.
From ManuscriptFullCutApplication Require Scheduled Replay Choices.
From ManuscriptFullCutOperator Require Original Raw.
From ManuscriptFullCutFunding Require Hardware Price.
From ManuscriptFullCutRoot Require Formation.
From ManuscriptFullCutObserver Require Tables.
From ManuscriptFormationGraph Require MeasuredRow RuleGraph ProductRows CutClause.
From ManuscriptFormationOperator Require Application.
From ManuscriptFundedBoard Require Board.
From ManuscriptTaggedProduct Require Rule6.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptShiftChoice Require Grade.
From ManuscriptHeightEquality Require Resources.
From ManuscriptFormationHeight Require Depth.
From ManuscriptArithmeticElaboration Require PhysicalOccurrence.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation key:=ManuscriptFullCutFunding.Price.key.
Local Abbreviation ext:=(binary GExtend).

Theorem from_tree G t tags a p q g lo hi W R V H z arg body i out j dd n
 (worker:Formation.worker ManuscriptFullCutObserver.Tables.X)(world:Agreement.trace G t tags)
 (old:derives G(model(t 20)(t 21)(Succ(t 20))))
 (app:derives G(row(t 20)(t 21)Tree[key a p q;RuleGraph.label RuleGraph.application a]))
 (occ:derives G(PhysicalOccurrence.occurs(t 20)(t 8)(key a p q)))
 (gap:le G(Succ(Succ(Succ lo)))hi)(size:le G hi(t 10))
 (lower:derives G(Scheduled.digit t lo W))(upper:derives G(Scheduled.digit t hi z))
 (raw:derives G(model W R(Succ W)))(earlier:derives G(Depth.model V H))
 (grow:le G V(Board.V W(key a p q)))
 (formation:derives G(MeasuredRow.pack W R V H(tj(a 0)(a 1)(binary TPi(a 4)(a 5))(unary TSort g))p))
 (dn:derives G(row(t 0)(t 1)Natural[a 0;n]))(ds:derives G(row(t 0)(t 1)Natural[dd;Succ n]))
 (arg_choice:Agreement.occurrence G t tags(a 0)(a 1)(a 7)arg)
 (body_choice:FormationChoice.selected G t tags dd(ext(a 1)(a 4))(a 5)body i)
 (result_choice:FormationChoice.selected G t tags(a 0)(a 1)(a 8)out j):
 derives G(Replay.agreement(t 0)(t 1)arg body out i j).
Proof.
 pose(fee:=Hardware.at_application _ _ _ _ _ _ _ _ _ (Agreement.entry _ _ _ world)app occ gap size lower upper).
 pose(ws:=and_left _ _ _(and_right _ _ _ fee)).
 eapply(ManuscriptFullCutOperator.Original.from_tree G (t 20)(t 21) W R V H a p q g _ old raw earlier app formation).
 intros J f d w h m opened. pose(b:=Raw.decoded(act f a)d).
 pose(world':=Grade.trace_move _ _ _ _ _ m world).
 pose(cmp:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world')))).
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ earlier)as ht;rewrite Depth.model_ren in ht.
 pose(forms:=ManuscriptFullCutOperator.Original.forms opened).
 pose(numbers:=forms);unfold ProductRows.data in numbers;cbn [ArithmeticClauseInvariant.formulas]in numbers.
 pose proof(m _ dn)as num;pose proof(m _ ds)as sn;rewrite fact_rename in num,sn.
 pose(eq:=Choices.successor J _ _ _ _ _ _ _ _ _ src cmp(m _ ws)(and_left _ _ _ numbers)num
  (and_left _ _ _(and_right _ _ _ numbers))sn).
 pose(B:=Grade.selection_move _ _ _ _ _ _ _ _ _ _ m body_choice);rewrite ArithmeticBinaryConstructors.binary_rename in B.
 pose(B':=Rule6.select_at _ _ _ _ _ _ _ _ _ _ _ _ B eq(eq_reflexivity _ _)(eq_reflexivity _ _)(eq_reflexivity _ _)).
 pose proof(m _ app)as tree;rewrite fact_rename in tree;cbn [map]in tree;
 unfold ManuscriptFullCutFunding.Price.key in tree;rewrite Application.code_ren,CutClause.label_ren in tree.
 pose proof(m _ occ)as hit;rewrite PhysicalOccurrence.occurs_ren in hit;unfold ManuscriptFullCutFunding.Price.key in hit;rewrite Application.code_ren in hit.
 pose proof(m _ grow)as inc;cbn [rename_formula]in inc;rewrite Board.v_ren in inc;
 unfold ManuscriptFullCutFunding.Price.key in inc;rewrite Application.code_ren in inc.
 pose proof(m _ lower)as low;pose proof(m _ upper)as high;unfold Scheduled.digit in low,high;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in low,high; unfold SourceLengths.index in low,high;cbn [rename_term]in low,high;rewrite ?ArithmeticCallSyntax.numeral_rename in low,high.
 unfold Replay.agreement;cbn[rename_formula];rewrite fact_rename.
 exact(Scheduled.from_family J(act f t)(rn f tags)b w(rn f p)(rn f q)h(rn f lo)(rn f hi)(rn f W)(rn f R)(rn f V)(rn f H)
  (rn f z)(rn f arg)(rn f body)(rn f i)(rn f out)(rn f j)worker world' tree hit(m _ gap)(m _ size)low high src ht inc
  (ManuscriptFullCutOperator.Original.guard opened)(ManuscriptFullCutOperator.Original.operand opened)forms
  (ManuscriptFullCutOperator.Original.measured opened)(ManuscriptFullCutOperator.Original.below opened)
  (Choices.occurrence_move _ _ _ _ _ _ _ _ _ m arg_choice)B'(Grade.selection_move _ _ _ _ _ _ _ _ _ _ m result_choice)).
Qed.
Print Assumptions from_tree.
