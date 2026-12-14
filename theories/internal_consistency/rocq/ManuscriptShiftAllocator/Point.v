From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticModelCarrier ArithmeticDomainSyntax ArithmeticTermTowerBounds ArithmeticFiniteSetActions ArithmeticAdditionCancellation ArithmeticAdditionOrder ArithmeticSourceModelWitnesses ArithmeticSuccessorDeductions.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets SubjectTags Storage.
From ManuscriptArithmeticElaboration Require Allocation.
From ManuscriptShiftNodes Require Space Graph Edges.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationOperator Require Tiles.
From ManuscriptFundedBoard Require Board Three.
From ManuscriptCutOffset Require Bank Actions Allocate.
From ManuscriptStandaloneWeak Require Site Fixed Operations.
From ManuscriptShiftInduction Require Walk Selected Formation Banks.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation tagger W H:=(SubjectTags.model(Storage.ceiling W)H).
Local Abbreviation cap B:=(ArithmeticFiniteSetActions.capacity(Succ B)).
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftAllocator Require Receiver.
From ManuscriptFormationGraph Require CutSpine.
Definition board W R a S H O T U N:=Receiver.installed W R a S H O T U N.
Record result G (e a:env):Type:=Result {
 old:derives G(fact(e 2)(Succ(e 1))Tree[a 11;Site.orig a]);
 raw:derives G(model(e 5)(e 6)(Succ(e 5)));depth:derives G(Depth.model(e 3)(e 4));
 observed:derives G(Models.models e);included:le G(e 1)(e 5);
 cutoff:le G(Add Zero(a 11))(e 5);amount:le G(Succ Zero)(e 5);
 image:derives G(Schema.edge e Zero(Succ Zero)(a 9)(a 13));
 answer:derives G(Selected.answer Schema.K e(a 11)(Site.orig a)(Site.out a)(Site.height a))
}.
Theorem at_tables G B R V H a S D O T U N v
 (W:=Workspace.price B)(e:=board W R a S D O T U N)
 (handlers:Walk.observations Schema.K Models.X)(rows:Site.rows G W R V H a)
 (src:derives G(model W R(Succ W)))(md:derives G(Depth.model V H))(vw:le G V W)
 (fit:forall i,i<17->le G(a i)B)(tables:derives G(Banks.models W(Site.height a)S D O))
 (bank:derives G(Banks.auxiliary W(Site.height a)S v))
 (allocated:derives G(Receiver.bundle W(e 5)S T U N)): result G e a.
Proof.
 pose(dst:=and_left _ _ _ tables).
 pose(wb:=ArithmeticTermTowerBounds.increasing 1024 G W).
 assert(wq:le G W(e 5)).
 { eapply transitive;[exact wb|];eapply transitive;[exact(ArithmeticTermTowerBounds.increasing 1024 G(Board.b W))|apply ArithmeticAdditionCancellation.extend_right]. }
 pose(one:=transitive _ _ _ _(ArithmeticSuccessorDeductions.successor_monotone _ _ _(zero G(a 2)))
    (Workspace.field _ _ _ _ _ 1(Site.ds rows))).
 pose(copied:=ArithmeticModelCarrier.original_fact G W(e 5) R S _ _ wq src dst(Site.left_shift rows)).
 pose(physical:=and_right _ _ _(and_right _ _ _ tables)).
 pose(original:=Operations.offset G e v (a 2)(a 9)(a 13)src bank physical(reflexive _ _)one(Site.subject rows)copied).
 pose(graph:=and_right _ _ _(and_right _ _ _ allocated)).
 pose(small:=Graph.on_board G W(Site.height a)).
 pose(mem:=Graph.from_edge G W(e 5)S(e 23)(e 24)(e 19)(e 20)Zero(Succ Zero)(a 9)(a 13)
   graph(reflexive _ _)small original).
 pose(edge:=Graph.copy G W(e 5)S(e 23)(e 24)(e 19)(e 20)Zero(Succ Zero)(a 9)(a 13)mem dst physical small original).
 assert(X:derives G(Models.models e))by exact(and_intro _ _ _ (and_left _ _ _ allocated)
  (and_intro _ _ _ (and_left _ _ _(and_right _ _ _ allocated))(and_intro _ _ _ graph(reflexive _ _)))).
 constructor;[exact(Site.typing rows)|exact dst|exact(and_left _ _ _(and_right _ _ _ tables))|exact X|exact wq|
  |exact(transitive _ _ _ _ one wq)|exact edge|].
 - eapply left_equality;[apply ArithmeticEquality.symmetry,ArithmeticAdditionOrder.left_zero|].
   exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0(Site.typing rows))wq).
 - eapply(Formation.at_formation G Schema.K Models.X _ B R V H a S D O v Schema.bounded_K handlers);try eassumption.
   rewrite Models.applied;exact X.
Qed.
Print Assumptions at_tables.
