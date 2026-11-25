(** Project a hidden product while retaining the concrete graph prices on
    which its arguments' standard readbacks depend. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticProjectedRawInput ArithmeticProductResidualHistories ArithmeticSourceModelWitnesses ArithmeticDomainSyntax
 ArithmeticParallelPassBounds ArithmeticParallelPassObservation ArithmeticParallelPassNodeView ArithmeticLambdaWorkerProfile ArithmeticNormalHistorySyntax ArithmeticGreedyProductProjection ArithmeticGreedyProductExposure
 ArithmeticGreedyProjectionObserver ArithmeticNeutralProjectionBudget ArithmeticNeutralTraceReadback ArithmeticTermTowerBounds ArithmeticSourceStageSelection
 ArithmeticSubstitutionNodeView ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticTermTowerBounds ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticDiscreteOrder ArithmeticTypedSourceParallelContractum ArithmeticTypedSourceSuperReplayHeight ArithmeticTypedSourceGreedyReplay.
Module ArithmeticNeutralFundedProduct.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Local Abbreviation rn:=rename_term.
Local Abbreviation ren:=ArithmeticParallelPassObservation.ren.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Local Abbreviation it:=iterate.
Local Abbreviation frame:=ArithmeticParallelPassObservation.frame.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Abbreviation pi:=(binary TPi).
Local Abbreviation fields:=ArithmeticGreedyProductProjection.fields.
Local Abbreviation projected:=ArithmeticGreedyProductProjection.projected.
Local Abbreviation graph:=ArithmeticGreedyProjectionObserver.graph.
Local Abbreviation small:=ArithmeticNeutralTraceReadback.fields.
Local Abbreviation node:=(ArithmeticSubstitutionNodeView.point ArithmeticBinaryConstructors.PiNode).
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation raw W R k x t y:=(fact R (Succ W) Substitute [k;x;t;y]).
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Opaque iterate.
Definition prices p v:=And (Le (p 0)(it 350 v))(And (Le (p 2)(it 350 v))(Le (p 4)(it 350 v))).
Lemma prices_ren p v f:rename_formula f (prices p v)=prices (ren f p)(rn f v).
Proof. unfold prices;cbn [rename_formula];rewrite iterate_rename;reflexivity. Qed.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac take m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Ltac grow h:=eapply transitive;[exact h|apply height_monotone;lia].
Definition project G p v n a b u r L X (P:derives G (frame p))(C:derives G (prices p v))
 (A:derives G (Le a (it 350 v)))(B:derives G (Le b (it 350 v)))(H:derives G (hist (p 0)(p 5) n (pi a b) u r L))
 (use:forall J f q,ext G J f->derives J (frame q)->derives J (win q (rn f v)(rn f a)(rn f b)(rn f r))->
 derives J (projected (q 0)(q 5)(rn f n)(rn f a)(rn f b)(rn f u)(rn f r))->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticNormalHistorySyntax.length_bound _ _ _ _ _ _ _ _ H) as rr.
 assert (m0:derives G (small p r v)).
 { repeat apply and_intro;first [grow (and_left _ _ _ C)|grow (and_left _ _ _ (and_right _ _ _ C))|grow (and_right _ _ _ (and_right _ _ _ C))|eapply transitive;[exact rr|grow (and_left _ _ _ C)]]. }
 eapply (ArithmeticGreedyProjectionObserver.fresh G p (Add a b));intros J f Z m M;pose proof (m _ P) as mp;rewrite ArithmeticParallelPassObservation.frame_rename in mp.
 eapply (use J f (graph (ren f p)(Add (rn f a)(rn f b)) Z) m).
 - exact (ArithmeticGreedyProjectionObserver.new_frame _ _ _ _ mp M).
 - pose proof (m _ C) as cp;rewrite prices_ren in cp.
   eapply ArithmeticNeutralProjectionBudget.generic;[pose proof (m _ m0) as qq;unfold small in qq;cbn [rename_formula] in qq;rewrite iterate_rename in qq;exact qq|get cp|get cp| |];first [solve [pose proof (m _ A) as aa;cbn [rename_formula] in aa;rewrite iterate_rename in aa;exact aa]|solve [pose proof (m _ B) as bb;cbn [rename_formula] in bb;rewrite iterate_rename in bb;exact bb]].
 - eapply (ArithmeticGreedyProductExposure.Binder.local false J (ren f p));[exact mp|exact M|pose proof (m _ H) as h;rewrite ArithmeticNormalHistorySyntax.history_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h].
Qed.
Definition with_node G p v W R n k x A B y u r T a b lift X (P:derives G (frame p))(C:derives G (prices p v))(BW:derives G (Le W (it 350 v)))
 (N:derives G (node R (Succ W) k x A B y a b lift))(H:derives G (hist (p 0)(p 5) n y u r T))
 (use:forall J f q s t L K,ext G J f->derives J (frame q)->derives J (Eq (rn f y)(pi (rn f a)(rn f b)))->derives J (win q (rn f v)(rn f a)(rn f b)(rn f r))->derives J (br (rn f W)(rn f R) q (rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f u)(rn f r)(rn f lift)(rn f a)(rn f b) s t L K)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (and_left _ _ _ N) as E;pose proof (and_right _ _ _ N) as fields0;pose proof (and_right _ _ _ fields0) as kids.
 assert (aa:derives G (Le a (it 350 v))) by (eapply transitive;[|exact BW];apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [k;x;A;a] 3 (and_left _ _ _ kids))).
 assert (bb:derives G (Le b (it 350 v))) by (eapply transitive;[|exact BW];apply ArithmeticDiscreteOrder.reflects;exact (field_bound _ _ _ Substitute [Succ k;lift;B;b] 3 (and_right _ _ _ kids))).
 assert (src:derives G (hist (p 0)(p 5) n (pi a b) u r T)).
 { apply and_intro;[eapply and_left;exact H|apply and_intro;[eapply and_left;eapply and_right;exact H|apply and_intro;[eapply ArithmeticNormalHistorySyntax.initial;exact H|apply and_intro;[|eapply ArithmeticNormalHistorySyntax.trace_rows;exact H]]]].
   eapply ArithmeticLambdaWorkerProfile.digit_value;[exact E|eapply ArithmeticNormalHistorySyntax.last;exact H]. }
 eapply (project G p v n a b u r T);[exact P|exact C|exact aa|exact bb|exact src|].
 intros J f q m fr win0 out0;eapply ArithmeticGreedyProductProjection.open_projected;[exact out0|];intros K g s t L H0 mv pro;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (fg:=fun i=>g(f i));pose (mm:=join G J K f g m mv).
 eapply (use K fg (ren g q) s t L H0 mm).
 - take mv fr ArithmeticParallelPassObservation.frame_rename.
 - pose proof (mm _ E) as eq;cbn [rename_formula] in eq;rewrite ArithmeticBinaryConstructors.binary_rename in eq;exact eq.
 - pose proof (mv _ win0) as pr;rewrite ArithmeticNeutralProjectionBudget.window_ren in pr;repeat rewrite ArithmeticEquality.rename_term_comp in pr;exact pr.
 - pose proof (mm _ N) as nd;rewrite ArithmeticSubstitutionNodeView.point_rename in nd;unfold br,ArithmeticProductResidualHistories.Binder.branches.
   apply and_intro;[eapply and_left;eapply and_right;exact nd|apply and_intro;[eapply and_left;do 2 eapply and_right;exact nd|apply and_intro;[do 3 eapply and_right;exact nd|]]];repeat rewrite ArithmeticEquality.rename_term_comp in pro;exact pro.
Qed.
Theorem observe G p v W R n k x A B y u r T X (P:derives G (frame p))(C:derives G (prices p v))(BW:derives G (Le W (it 350 v)))
 (M:derives G (model W R (Succ W)))(S:derives G (raw W R k x (pi A B) y))(H:derives G (hist (p 0)(p 5) n y u r T))
 (use:forall J f q lift a b s t L K,ext G J f->derives J (frame q)->derives J (Eq (rn f y)(pi a b))->derives J (win q (rn f v) a b (rn f r))->derives J (br (rn f W)(rn f R) q (rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f u)(rn f r) lift a b s t L K)->derives J (rename_formula f X)):derives G X.
Proof.
 pose proof (ArithmeticSubstitutionNodeView.node_view _ ArithmeticBinaryConstructors.PiNode W R k x A B y M S) as ch.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact ch];unfold ArithmeticQuantifierBlocks.raise.
 match goal with |-derives (?U::?K) _=>pose (m:=ArithmeticSourceModelWitnesses.under_block 3 G W U);pose proof (here K U) as ns end.
 set (f:=fun i=>3+i);eapply (with_node _ (ren f p)(rn f v)(rn f W)(rn f R)(rn f n)(rn f k)(rn f x)(rn f A)(rn f B)(rn f y)(rn f u)(rn f r)(rn f T)(Var 2)(Var 1)(Var 0));[take m P ArithmeticParallelPassObservation.frame_rename|take m C prices_ren|pose proof (m _ BW) as w0;cbn [rename_formula] in w0;rewrite iterate_rename in w0;exact w0|exact ns|take m H ArithmeticNormalHistorySyntax.history_rename|].
 intros J g q s t L K mv frm eq window proj;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (use J (fun i=>g(f i)) q (rn g (Var 0))(rn g (Var 2))(rn g (Var 1)) s t L K (join _ _ _ _ _ m mv) frm);[repeat rewrite ArithmeticEquality.rename_term_comp in eq;exact eq|repeat rewrite ArithmeticEquality.rename_term_comp in window;exact window|repeat rewrite ArithmeticEquality.rename_term_comp in proj;exact proj].
Qed.
End ArithmeticNeutralFundedProduct.
Print Assumptions ArithmeticNeutralFundedProduct.observe.
