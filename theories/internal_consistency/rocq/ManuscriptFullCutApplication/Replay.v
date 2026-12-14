(** Compare both independent choices at the literal application label. The
    physical operand key bounds its own height; the operator key pays for the
    family. The application pays for the replayed result. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticModelCarrier ArithmeticAdditionCancellation.
From ManuscriptFullCutApplication Require Align.
From ManuscriptFullCutFunding Require Price.
From ManuscriptFullCutRoot Require Entrance Formation.
From ManuscriptFullCutWalk Require Walk.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationGraph Require CutCollect CutCodomain RuleGraph.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptFundedSource Require Fees.
From ManuscriptShiftSchema Require Models.
From ManuscriptFormationHeight Require Depth.
From ManuscriptLookupFull Require Rows.
From ManuscriptHeightEquality Require Resources.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).

Definition agreement W R u B X i j:=And(row W R Substitute[Zero;u;B;X])(Eq i j).
Theorem at_application G t tags X W R V H Q S b U K extra a p q f h ds rank n g
 u lu b0 lb arg body i out j
 (cap:=ManuscriptFullCutFunding.Price.key a p q)
 (e:=Entrance.window W R V H Q S b cap q(a 0)(a 1)(a 4)ds(a 7)(a 5)rank U K extra)
 (observers:Formation.worker X)(tables:derives G(subst_formula e X))
 (world:Agreement.trace G t tags)(src:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available e))
 (ambient:derives G(Inputs.ambient e))(tagger:derives G(Rows.tags Q(e 22)))
 (observer:derives G(model(e 25)(e 26)(Succ(e 25))))
 (ws:le G W(t 0))(qs:le G Q(t 0))(vs:le G V(t 18))(ms:le G(e 25)(t 0))(limit:le G cap(t 8))
 (original:derives G(Original.data e n g))(sub:derives G(row W R Substitute[Zero;a 7;a 5;a 8]))
 (operand:derives G(Rows.rows W R V H(tj(a 0)(a 1)(a 7)(a 4))q q q(e 21)u lu))
 (family:derives G(Rows.rows W R V H(CutCodomain.old e)p f h(e 21)b0 lb))
 (arg_choice:Agreement.occurrence G t tags(a 0)(a 1)(a 7)arg)
 (body_choice:FormationChoice.selected G t tags ds(ext(a 1)(a 4))(a 5)body i)
 (result_choice:FormationChoice.selected G t tags(a 0)(a 1)(a 8)out j):
 derives G(agreement(t 0)(t 1)arg body out i j).
Proof.
 pose(fam:=and_left _ _ _ family). pose(old:=and_left _ _ _ operand).
 pose(measured:=and_left _ _ _(and_right _ _ _ fam)). pose(under_op:=and_right _ _ _(and_right _ _ _ fam)).
 pose(paid:=ManuscriptFullCutFunding.Price.at_application G a p q h under_op).
 pose(operand_tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ operand))).
 pose(family_tag:=and_left _ _ _(and_right _ _ _(and_right _ _ _ family))).
 pose(numbers:=and_right _ _ _(and_right _ _ _(and_right _ _ _ original))).
 pose(dn:=and_left _ _ _ original). pose(next:=and_left _ _ _ numbers). pose(gr:=and_right _ _ _ numbers).
 pose(result:=Formation.run G X W R V H Q S b cap q(a 0)(a 1)(a 4)ds(a 7)(a 5)rank U K extra f h(a 8)n u lu b0 lb
   observers tables src fund ambient(and_left _ _ _ old)(and_left _ _ _ fam)measured sub paid tagger family_tag operand_tag dn next).
 pose(maximum:=transitive _ _ _ _ (ManuscriptFullCutFunding.Price.at_application G a p q p(reflexive _ _))limit).
 pose(pbound:=transitive _ _ _ _ (CutCodomain.below_charge G q p)maximum).
 pose(qbound:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G q _)maximum).
 pose(rows:=Align.at_root G t tags e(a 8)n g q q q u lu f h p b0 lb(CutCodomain.root_cost q h)arg body i out j
    world src(and_left _ _ _ fund)(and_left _ _ _(and_right _ _ _ fund))ws qs vs qbound pbound(transitive _ _ _ _ paid limit)
    dn next gr operand family result arg_choice body_choice result_choice).
 pose(dst:=Resources.original _ _ (and_left _ _ _(and_right _ _ _(Agreement.entry _ _ _ world)))).
 exact(and_intro _ _ _ (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ ms observer dst(and_left _ _ _ rows))(and_right _ _ _ rows)).
Qed.
Print Assumptions at_application.
