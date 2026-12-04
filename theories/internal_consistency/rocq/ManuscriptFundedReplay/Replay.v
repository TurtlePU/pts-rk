(** Recover measured formation from the original application and product
    formation guards at a prescribed receiver and an arbitrary measured h. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds.
From ManuscriptFormationGraph Require CutFrames CutSpine CutCodomain CutWalk CutCollect CutAppBase MeasuredRow RuleGraph.
From ManuscriptFormationHeight Require Depth.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedSource Require Fees.
From ManuscriptFundedReplay Require Dispatch Inputs.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).

Lemma bounded_ambient e:bounded(Inputs.ambient e).
Proof. unfold Inputs.ambient,CutFrames.geometry,Fees.conditions;
 repeat first[apply Inputs.small|apply CutSpine.certified_small|apply ArithmeticOffsetShiftProgram.model_bounded|
 apply bounded_and|constructor]. Qed.

Section At.
Context (G:list formula)(W R V H Q S b cap q d D A ds u B g U K c h y:term).
Let e:=CutCodomain.window W R V H Q S b cap q d D A ds u B g U K.
Context (rest:Dispatch.remaining)(source:derives G(model W R(Succ W)))
 (fund:derives G(CutCollect.available e))(fees:derives G(Fees.conditions e))
 (operand:derives G(row W R Tree[q;tj d D u A]))(family:derives G(row W R Tree[c;CutCodomain.old e]))
 (measured:derives G(Depth.tree V H c h))(paid:derives G(Le(CutCodomain.root_cost q h)cap)).
Let width:=transitive _ _ _ _(ArithmeticTermTowerBounds.increasing 1024 G W)(and_left _ _ _ fees).

Theorem from_data n g0 (geometry:derives G(CutFrames.geometry e))(data:derives G(Original.data e n g0))
 (sub:derives G(row W R Substitute[Zero;u;B;y])):
 derives G(MeasuredRow.pack Q S V H(CutCodomain.dest e y)(CutCodomain.root_cost q h)).
Proof.
 apply(CutCodomain.from_family G Frame.opened(Inputs.ambient Var) W R V H Q S b cap q d D A ds u B g U K c h y
   Frame.bounded_opened(Dispatch.adapters rest));try assumption.
 rewrite Inputs.applied;exact(and_intro _ _ _ geometry(and_intro _ _ _ fees(Inputs.put _ _ _ _ data))).
Qed.

Theorem from_application n f i vi g0 max mx
 (offset:derives G(ArithmeticOffsetShiftProgram.model U S(Succ Q)K(Succ U)))
 (application:derives G(RuleGraph.guard W R RuleGraph.application(Original.app e n f y)))
 (formation:derives G(RuleGraph.guard W R RuleGraph.product(Original.product e n i vi g0 max mx))):
 derives G(MeasuredRow.pack Q S V H(CutCodomain.dest e y)(CutCodomain.root_cost q h)).
Proof.
 pose(root:=Original.from_guards G e n f y i vi g0 max mx application formation).
 apply(from_data n g0);[|exact(and_left _ _ _ root)|exact(and_right _ _ _ root)].
 apply and_intro;[exact(CutAppBase.root _ e q c operand family width)|].
 repeat first[exact offset|exact width|apply eq_reflexivity|apply and_intro].
Qed.
End At.
Print Assumptions bounded_ambient.
Print Assumptions from_data.
Print Assumptions from_application.
