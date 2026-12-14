(** One graph, one literal witness and both original checking relations. *)
From Stdlib Require Import List Lia.
From ObserverExpansionPriced Require Export ScratchPrice.
From ObserverExpansion Require WalkProgram WalkObserver WalkCollect WalkSyntax Redex Rows.
From ManuscriptObserverWindow Require CostFormation.
From PTSrk.SelfConsistency Require Import ArithmeticClauseFormula ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticWitnessAssignments ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticTermTowerBounds.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTreeCodes.ArithmeticTreeCodes
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Definition parts T S Y L a E A b u q p k ys es e:=And(Redex.parts T S a E A b u q ys e es)
 (WalkCostGraft.bounded_weight Y L q(CostGraft.witness ys e es)p(WalkCostGraft.cap k)).
Definition packet X T S Y L a E A b u q p k:=ArithmeticBoundedQuantifierBlocks.exists_block 3 X
 (parts(up 3 T)(up 3 S)(up 3 Y)(up 3 L)(up 3 a)(up 3 E)(up 3 A)(up 3 b)(up 3 u)(up 3 q)(up 3 p)(up 3 k)(Var 2)(Var 1)(Var 0)).
Lemma parts_sub T S Y L a E A b u q p k ys es e s:subst_formula s(parts T S Y L a E A b u q p k ys es e)=
 parts(subst_term s T)(subst_term s S)(subst_term s Y)(subst_term s L)(subst_term s a)(subst_term s E)(subst_term s A)
 (subst_term s b)(subst_term s u)(subst_term s q)(subst_term s p)(subst_term s k)(subst_term s ys)(subst_term s es)(subst_term s e).
Proof. unfold parts,WalkCostGraft.bounded_weight;cbn[subst_formula];rewrite Redex.parts_sub,Payment.witness_sub;reflexivity. Qed.
Lemma parts_ren T S Y L a E A b u q p k ys es e f:rename_formula f(parts T S Y L a E A b u q p k ys es e)=
 parts(rn f T)(rn f S)(rn f Y)(rn f L)(rn f a)(rn f E)(rn f A)(rn f b)(rn f u)(rn f q)(rn f p)(rn f k)(rn f ys)(rn f es)(rn f e).
Proof. unfold parts,WalkCostGraft.bounded_weight;cbn[rename_formula];rewrite Redex.parts_ren,Payment.witness_ren;reflexivity. Qed.
Lemma packet_ren X T S Y L a E A b u q p k f:rename_formula f(packet X T S Y L a E A b u q p k)=
 packet(rn f X)(rn f T)(rn f S)(rn f Y)(rn f L)(rn f a)(rn f E)(rn f A)(rn f b)(rn f u)(rn f q)(rn f p)(rn f k).
Proof. unfold packet;rewrite ArithmeticBoundedClauseSyntax.block_rename,parts_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma pack G X T S Y L a E A b u q p k ys es e
 (bounds:Rows.fits G X [e;es;ys])(P:derives G(parts T S Y L a E A b u q p k ys es e)):
 derives G(packet X T S Y L a E A b u q p k).
Proof. unfold packet;eapply(ArithmeticWitnessAssignments.witnesses _ 3 X _ (fun j=>nth j[e;es;ys]Zero)).
 - intros;apply Rows.field_at,bounds.
 - rewrite parts_sub,!ArithmeticLocalAssignments.assign_up;exact P.
Qed.
Lemma observer_ren V B X f:rn f(WalkObserver.width V B X)=WalkObserver.width(rn f V)(rn f B)(rn f X).
Proof. unfold WalkObserver.width,WalkObserver.pool;rewrite ArithmeticCallSyntax.pair_rename,!iterate_rename,ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma walk_ren B f:rn f(WalkCollect.width B)=WalkCollect.width(rn f B).
Proof. unfold WalkCollect.width;rewrite !iterate_rename;reflexivity. Qed.
Lemma cost_ren_width X k f:rn f(ScratchPrice.width X k)=ScratchPrice.width(rn f X)(rn f k).
Proof. reflexivity. Qed.
Ltac carry mv h:=let v:=fresh in pose proof(mv _ h) as v;unfold cost,ask,wt in v;
 rewrite ?CostProgram.model_ren,?WalkProgram.model_ren,?ArgumentSelection.model_rename,?ArithmeticCheckerFacts.model_rename,?fact_rename in v;
 cbn [map fst snd rename_term rename_formula] in v;rewrite ?observer_ren,?walk_ren,?cost_ren_width in v;exact v.
Theorem from_models G W R V H U K X J T S L B a E A b u y q d p k
 (raw:derives G(ArithmeticCheckerFacts.model W R(Succ W)))(old:derives G(ObservationProgram.model V R(Succ W)H))
 (costs:derives G(CostProgram.model U K))(wm:derives G(WalkProgram.model X R W J))
 (dest:derives G(ObservationProgram.model T R(Succ W)S))(measure:derives G(CostProgram.model(ScratchPrice.width X k)L))
 (wfit:derives G(Le W B))(vfit:derives G(Le V B))(ann:derives G(Le A B))
 (space:derives G(Le(WalkCollect.width B)X))(room:derives G(Le(WalkObserver.width V B X)T))
 (cut:derives G(fact R(Succ W) Substitute[Zero;u;b;y]))(incoming:derives G(accepted V H U K true a E y q d p k)):
 derives G(packet X T S (ScratchPrice.width X k)L a E A b u q p k).
Proof. pose(obs:=and_left _ _ _ incoming);pose(wt0:=and_right _ _ _ incoming).
 assert(Q:derives G(fact S(Succ T) Scope[q])).
 { eapply(CostFormation.from_weight _ U K T S R(Succ W)(WalkObserver.pool B X) true q d p k);
   [exact costs|exact dest|exact(WalkObserver.room _ _ _ _ _ room)|exact wt0|].
   eapply transitive;[exact(Rows.within _ _ _ _ _ 3 obs)|eapply transitive;[exact vfit|]].
   eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound|apply increasing]. }
 pose(walk:=WalkCollect.from_original G true W R V H X J B Zero u b y a E q d raw old wm wfit vfit space cut obs).
 eapply WalkSyntax.use_result;[exact walk|];intros ctx f ys es e mv D;rewrite packet_ren,cost_ren_width.
 pose(g:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ D))).
 eapply(pack _ _ _ _ _ _ _ _ _ _ _ _ _ _ ys es e).
 - cbn [Rows.fits];repeat split;first[exact tt|exact(Rows.within _ _ _ _ _ 8 g)|exact(Rows.within _ _ _ _ _ 7 g)|exact(Rows.within _ _ _ _ _ 6 g)].
 - apply and_intro.
   + eapply(WalkObserver.from_walk _ (rn f W)(rn f R)(rn f V)(rn f H)(rn f X)(rn f J) _ _ (rn f B) _ _ _ _ _ (rn f y) _ (rn f d));
     first[carry mv raw|carry mv old|carry mv wm|carry mv dest|carry mv wfit|carry mv vfit|carry mv ann|carry mv room|carry mv cut|carry mv obs|carry mv Q|exact g].
   + eapply(ScratchPrice.actual_walk _ (rn f X)(rn f J)(rn f R)(rn f W)(rn f U)(rn f K) _ Zero (rn f b) _ (rn f d));
     [carry mv wm|carry mv costs|carry mv measure|exact g|change(derives ctx(cost(rn f U)(rn f K)true(rn f q)(rn f d)(rn f p)(rn f k)));
     pose proof(mv _ wt0) as h;change(derives ctx(rename_formula f(cost U K true q d p k))) in h;rewrite WalkAccounts.cost_ren in h;exact h].
Qed.
Print Assumptions from_models.
