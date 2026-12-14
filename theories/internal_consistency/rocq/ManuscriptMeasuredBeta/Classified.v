(** Formation of the common beta classifier, at the same physical key as
    the two endpoints.  Slot 1 is the family formation and slot 3 the
    operand.  The beta guard already records their literal cut output. *)
From Stdlib Require Import List Lia.
From ManuscriptMeasuredBeta Require Rows Endpoint.
From ManuscriptMeasuredBetaCut Require Physical Endpoint.
From ManuscriptMeasuredRules Require Ports Classifier Generic Stronger.
From ManuscriptFormationDepth Require Recurrence.
From ManuscriptFormationGraph Require CutCodomain RuleGraph MeasuredRow.
From ManuscriptOriginalReplay Require Formation.
From ManuscriptFundedBoard Require Three Board.
From ManuscriptFormationOperator Require Side Reserve Packet Tiles Staged.
From ManuscriptFormationStages Require StagePrice.
From ManuscriptCutOffset Require Allocate.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticIteratedEnvironmentBounds
 ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticFiniteSetActions ArithmeticTermTowerBounds ArithmeticAdditionCancellation.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn := rename_term.
Local Abbreviation le G n m := (derives G(Le n m)).
Local Abbreviation tree W R p j := (fact R(Succ W)Tree[p;j]).

Lemma family_charge G a p f t u :
 le G (CutCodomain.root_cost u f) (Rows.root a p f t u).
Proof.
 eapply transitive; [apply CutCodomain.fee|].
 exact (Recurrence.two G _ _ [p;f;t;u] 3 1 u f u f eq_refl eq_refl
          (reflexive _ _)(reflexive _ _)).
Qed.

Theorem at_tables G W R c (a:env) f u S H K
 (raw:derives G(model W R(Succ W)))
 (tables:derives G(Three.models(Board.Q W c)(Board.V W c)(Board.U W)S H K))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (family:derives G(tree W R f (Rows.second a)))
 (operand:derives G(tree W R u (Rows.fourth a)))
 (paid:le G(CutCodomain.root_cost u f)c):
 derives G(MeasuredRow.pack(Board.Q W c)S(Board.V W c)H
             (tj(a 0)(a 1)(a 12)(unary TSort(a 9)))c).
Proof.
 pose(board:=Board.from_tables G W R c u(a 0)(a 1)(a 4)(a 3)(a 7)(a 5)(a 9)
               f S H K raw operand family tables).
 pose(funds:=Tiles.ready G W R c S H K tables).
 pose(entry:=Physical.entry G W R c u a S H K guard).
 eapply Side.height; [exact paid|].
 exact(Formation.measured G W R(Board.V W c)H(Board.Q W c)S(Board.b W)c
         u(a 0)(a 1)(a 4)(a 3)(a 7)(a 5)(a 9)(Board.U W)K f f(a 12)
         raw(and_left _ _ _ funds)(and_right _ _ _ funds)operand family
         (Board.measured _ _ _ board)paid(a 2)(a 11)(Board.geometry _ _ _ board)
         (and_left _ _ _ entry)(and_right _ _ _(and_right _ _ _ entry))).
Qed.

Lemma from_children G W R c lo out (a:env) f u
 (raw:derives G(model W R(Succ W)))(guard:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (family:derives G(tree W R f (Rows.second a)))(operand:derives G(tree W R u (Rows.fourth a)))
 (paid:le G(CutCodomain.root_cost u f)c)(small:le G W lo)(cap:le G c lo)
 (rise:le G(ArithmeticTermTowerBounds.iterate 2442 lo)out):
 derives G(Reserve.typed out(a 0)(a 1)(a 12)c).
Proof.
 apply(Reserve.put _ _ _ _ _ _ (StagePrice.cost W c)
   (ManuscriptMeasuredBetaCut.Endpoint.funded G W c lo out small cap rise)).
 eapply(Tiles.open_tables G(Board.Q W c)(Board.V W c)(Board.U W)).
 intros J v move S H K smallS smallH tables.
 unfold Board.U in tables; rewrite Board.q_ren,Board.v_ren,Allocate.images_ren in tables.
 rewrite Board.q_ren in smallS; rewrite Board.v_ren in smallH.
 pose proof(move _ raw)as src; rewrite model_rename in src.
 pose proof(move _ guard)as gd; rewrite Generic.guards in gd.
 pose proof(move _ family)as fm; unfold Rows.second in fm; rewrite fact_rename in fm;
   cbn[map] in fm; rewrite ArithmeticTypedSourceTreeViews.tj_rename,
      ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename in fm.
 pose proof(move _ operand)as arg; unfold Rows.fourth in arg; rewrite fact_rename in arg;
   cbn[map] in arg; rewrite ArithmeticTypedSourceTreeViews.tj_rename in arg.
 pose(ac:=act v a). pose(q:=Board.Q(rn v W)(rn v c)). pose(h:=Board.V(rn v W)(rn v c)).
 pose(formed:=at_tables J(rn v W)(rn v R)(rn v c)ac(rn v f)(rn v u)
                S H K src tables gd fm arg(move _ paid)).
 pose(raw_to_depth:=ArithmeticTermTowerBounds.increasing 256 J q).
 pose(depth_to_store:=Staged.store_floor J h).
 pose(bank:=fun i=>nth i[q;S;h;H;ac 9]Zero).
 rewrite Packet.moved. unfold StagePrice.cost,ArithmeticFiniteSetActions.capacity;
   cbn[rename_term]; rewrite Board.v_ren.
 apply(Packet.put _ _ _ _ _ _ bank).
 - intros [|[|[|[|[|i]]]]] index;try lia;cbn [bank nth].
   + exact(transitive _ _ _ _ raw_to_depth depth_to_store).
   + exact(transitive _ _ _ _ smallS(ArithmeticIteratedEnvironmentBounds.capacity_monotone _ _ _ raw_to_depth)).
   + exact depth_to_store.
   + exact smallH.
   + pose(wb:=ArithmeticTermTowerBounds.increasing 1024 J(rn v W)).
     pose(bq:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 J(Board.b(rn v W)))
               (ArithmeticAdditionCancellation.extend_right J _ (Add(rn v c)
                (GraftBudget.limit(Workspace.price(Board.b(rn v W)))(rn v c))))).
     exact(transitive _ _ _ _ (Rows.bounded J _ _ ac gd 9 ltac:(lia))
       (transitive _ _ _ _ wb(transitive _ _ _ _ bq(transitive _ _ _ _ raw_to_depth depth_to_store)))).
 - exact(and_intro _ _ _ (and_left _ _ _ tables)
          (and_intro _ _ _ (and_left _ _ _(and_right _ _ _ tables))formed)).
Qed.

Theorem formation G W R lo out (a:env) ps (c:=RuleGraph.digit RuleGraph.beta a ps)
 (size:length ps=length(RuleGraph.kids RuleGraph.beta a))
 (raw:derives G(model W R(Succ W)))(node:derives G(tree W R c (RuleGraph.label RuleGraph.beta a)))
 (guard:derives G(RuleGraph.guard W R RuleGraph.beta a))
 (ticket:derives G(Ports.ticket W R lo out RuleGraph.beta a ps)):
 derives G(Reserve.typed out(a 0)(a 1)(a 12)c).
Proof.
 destruct ps as [|p [|f [|t [|u [|i rest]]]]];try discriminate.
 pose(child:=fun i (ix:i<4)=>and_left _ _ _
  (Ports.child G W R lo out RuleGraph.beta a [p;f;t;u] i eq_refl ix ticket)).
 pose(small:=and_left _ _ _ ticket).
 exact(from_children G W R c lo out a f u raw guard(child 1 ltac:(lia))(child 3 ltac:(lia))
         (family_charge G a p f t u)small(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 node)small)
         (and_left _ _ _(and_right _ _ _ ticket))).
Qed.

Theorem at_rule : Generic.at_rule Classifier.joint RuleGraph.beta.
Proof.
 intros G W R lo out a ps size raw node guard credit.
 pose(ticket:=Stronger.forget G W R lo out RuleGraph.beta a ps size node credit).
 apply(Classifier.put _ _ _ _ _ _ _ _
        (ManuscriptMeasuredBeta.Endpoint.at_rule G W R lo out a ps size raw node guard ticket)).
 exact(formation G W R lo out a ps size raw node guard ticket).
Qed.
Print Assumptions at_tables.
Print Assumptions formation.
Print Assumptions at_rule.
