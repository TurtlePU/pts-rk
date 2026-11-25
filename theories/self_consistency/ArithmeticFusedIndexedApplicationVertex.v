(** Companion paths for the hidden product, the argument and the classifier
    of an application. All three use the insertion of the actual query. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDigitBounds ArithmeticWorkerBodyRankOneResult ArithmeticAdditionCancellation ArithmeticSuccessorDeductions
 ArithmeticClauseFormula ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticNormalizedProgram
 ArithmeticNormalizedFacts ArithmeticNormalViews ArithmeticNormalAtomicView ArithmeticBinaryConstructors ArithmeticArgumentPruning
 ArithmeticTypingOffsetParameters ArithmeticTypingOffsetModels ArithmeticTypingOffsetSetup ArithmeticTypingOffsetTransport ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetOrigin ArithmeticOffsetShiftNodeView ArithmeticStandardOffsetSetup ArithmeticStandardProgram ArithmeticHeadPathProgram
 ArithmeticSubstitutionModelRecovery ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureGuardedWorld ArithmeticFusedGradedPaths
 ArithmeticFusedGradedLookup ArithmeticFusedInsertionPaths ArithmeticFusedPathClosure ArithmeticFusedPathAnnotation ArithmeticFusedJointPathLambda
 ArithmeticFusedIndexedProductEdge ArithmeticFusedIndexedApplicationSquare ArithmeticFusedJointPathTransport ArithmeticFusedIndexedProductPath.
Module ArithmeticFusedIndexedApplicationVertex.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation node:=ArithmeticFusedInsertionPaths.node.
Local Abbreviation pi:=(binary TPi). Local Abbreviation app:=(binary TApp). Local Abbreviation sort:=(unary TSort).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation rn:=rename_term.
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Record parameters:=Parameters {joint:ArithmeticFusedJointPathLambda.parameters; cost:term; number:term; sort_b:term; index_b:term; index_a:term;
 head_node:term; arg_node:term; class_node:term; small_table:term; heads:term; standard:term; size:term}.
Definition map (f:term->term) (t:ArithmeticFusedJointPathLambda.parameters) p:=Parameters t (f (cost p)) (f (number p)) (f (sort_b p)) (f (index_b p)) (f (index_a p))
 (f (head_node p)) (f (arg_node p)) (f (class_node p)) (f (small_table p)) (f (heads p)) (f (standard p)) (f (size p)).
Definition ren f p:=map (rn f) (ArithmeticFusedJointPathLambda.ren f (joint p)) p.
Definition sub f p:=map (subst_term f) (ArithmeticFusedJointPathLambda.sub f (joint p)) p.
Local Abbreviation world p:=(ArithmeticFusedJointPathLambda.world (joint p)). Local Abbreviation core p:=(ArithmeticFusedFutureGuardedWorld.core (world p)).
Local Abbreviation seen p n t:=(ArithmeticFusedPathAnnotation.state (core p) (ArithmeticFusedJointPathLambda.width0 (joint p)) (ArithmeticFusedJointPathLambda.nodes (joint p)) (ArithmeticFusedJointPathLambda.nt (joint p)) (ArithmeticFusedJointPathLambda.supp (joint p)) (ArithmeticFusedJointPathLambda.st (joint p)) n t).
Local Abbreviation arc p x l n D t B:=(ArithmeticFusedGradedPaths.path (world p) (ArithmeticFusedJointPathLambda.seed (joint p)) (ArithmeticFusedJointPathLambda.grade (joint p)) x (node l n D t B)).
Local Abbreviation grd p b j:=(fact (ArithmeticTypingOffsetParameters.src_original (core p)) (Succ (ArithmeticTypingOffsetParameters.src_bound (core p))) Natural [b;j]).
Definition terms p l n D f u A B V:=
 And (ArithmeticFusedJointPathLambda.vertex (joint p) l n D A B (sort (sort_b p)))
 (And (arc p (head_node p) l n D f (pi A B)) (And (arc p (arg_node p) l n D u A)
 (And (arc p (class_node p) l n D V (sort (sort_b p)))
 (And (seen p n (pi A B)) (And (seen p n u) (seen p n V)))))).
Definition vertex p l n D f u A B V s:=And (terms p l n D f u A B V)
 (ArithmeticFusedIndexedApplicationSquare.state (core p) (ArithmeticFusedFutureGuardedWorld.price (world p)) (cost p) n u B V (number p) s).
Definition resources p:=let q:=core p in let s:=ArithmeticTypingOffsetParameters.standards q in let z:=ArithmeticStandardOffsetSetup.src_bound s in
 And (ArithmeticFusedIndexedProductPath.inputs (joint p) (size p) (index_a p) (sort_b p) (index_b p))
 (And (ArithmeticFusedIndexedApplicationSquare.room q (ArithmeticFusedFutureGuardedWorld.price (world p)) (cost p))
 (And (model (ArithmeticSubstitutionModelRecovery.size (ArithmeticFusedFutureGuardedWorld.price (world p))) (small_table p) (Succ (ArithmeticSubstitutionModelRecovery.size (ArithmeticFusedFutureGuardedWorld.price (world p)))))
 (And (ArithmeticHeadPathProgram.model z (ArithmeticStandardOffsetSetup.src_aux s) (Succ z) (heads p)) (ArithmeticStandardProgram.model z (heads p) (Succ z) (standard p))))).
Local Abbreviation req p n D t B d I k Y y V:= (ArithmeticFusedGradedPaths.possible (world p) (ArithmeticFusedJointPathLambda.seed (joint p)) (ArithmeticFusedJointPathLambda.grade (joint p)) n D t B d I k Y y V).
Definition reseat G p n D t B d I k Y y V t' B' y' V' (r:derives G (req p n D t B d I k Y y V))
 (x:derives G (off (core p) k d t' y')) (z:derives G (off (core p) k d B' V')):
 derives G (req p n D t' B' d I k Y y' V').
Proof. apply and_intro;[apply and_intro;[apply and_intro;[exact (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ r)))|apply and_intro;assumption]|exact (and_right _ _ _ (and_left _ _ _ r))]|exact (and_right _ _ _ r)]. Defined.
Definition extend G p x l n D t B d I k Y y V (charge:derives G (Le (Add l d) (ArithmeticFusedFutureGuardedWorld.reach (world p))))
 (r:derives G (req p n D t B d I k Y y V)) (prev:derives G (arc p x l n D t B)):
 derives G (arc p x (Add l d) (Add n d) Y y V).
Proof. eapply ArithmeticFusedPathClosure.compose;[exact prev|eapply (ArithmeticFusedGradedPaths.edge G (world p) (ArithmeticFusedJointPathLambda.seed (joint p)) (ArithmeticFusedJointPathLambda.grade (joint p)) l n D t B d I k Y y V);assumption]. Defined.
Definition pi_children G q n A B (m:derives G (ArithmeticTypingOffsetSetup.conditions q)) (nf:derives G (ArithmeticFusedPathAnnotation.normal q n (pi A B))):
 derives G (ArithmeticNormalViews.children ArithmeticBinaryConstructors.PiNode (ArithmeticTypingOffsetParameters.src_aux q) (Succ (ArithmeticTypingOffsetParameters.src_bound q)) n A B).
Proof. eapply ArithmeticNormalViews.node_children;[exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)|].
 eapply ArithmeticNormalAtomicView.normal_atomic;[discriminate|exact (ArithmeticTypingOffsetSetup.source_auxiliary _ _ m)|exact nf]. Defined.
Definition named_offset G q k d t x y (eq:derives G (Eq x y)) (h:derives G (off q k d t x)):
 derives G (off q k d t y).
Proof. eapply ArithmeticFactTransport.transport;[|exact h];repeat split;first [apply eq_reflexivity|exact eq]. Defined.
Definition named G p l n D f u A B V s d I k Y y V' f' u' Z A' B' s'
 (p0:=joint p) (q:=core p) (w:=world p) (o:=ArithmeticFusedJointPathLambda.width0 p0) (n':=Add n d) (l':=Add l d)
 (all:derives G (resources p)) (prev:derives G (vertex p l n D f u A B V s))
 (r:derives G (req p n D (app f u) V d I k Y y V'))
 (paid:derives G (Le l' (ArithmeticFusedFutureGuardedWorld.reach w))) (depth:derives G (Le n' o))
 (fv:derives G (ArithmeticOffsetShiftNodeView.point ArithmeticBinaryConstructors.AppNode (ArithmeticTypingOffsetParameters.offset_table q) (Succ (ArithmeticTypingOffsetParameters.offset_bound q)) k d f u y f' u'))
 (po:derives G (off q k d (pi A B) Z))
 (pv:derives G (ArithmeticOffsetShiftNodeView.point ArithmeticBinaryConstructors.PiNode (ArithmeticTypingOffsetParameters.offset_table q) (Succ (ArithmeticTypingOffsetParameters.offset_bound q)) k d A B Z A' B'))
 (so:derives G (off q k d s s')):
 derives G (vertex p l' n' Y f' u' A' B' V' s').
Proof.
 pose proof (and_left _ _ _ all) as rs. pose proof (and_left _ _ _ rs) as mq.
 pose proof (and_left _ _ _ (and_right _ _ _ rs)) as r0.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ rs))) as room.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rs)))) as gr.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ rs)))) as fit.
 pose proof (and_left _ _ _ prev) as h. pose proof (and_left _ _ _ h) as vv.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ r))) as world0.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G q d I n D k Y mq (and_right _ _ _ world0)) as next.
 pose (q':=ArithmeticTypingOffsetReamount.at_amount q d I).
 pose proof (ArithmeticTypingOffsetTransport.cutoff G q' n D k Y next ltac:(field (and_right _ _ _ world0))) as hk.
 pose proof (ArithmeticFusedFutureInsertionBinder.grade_shift G q d I n D k Y (sort_b p) (index_b p) mq
    (and_right _ _ _ world0) ltac:(field (and_right _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ vv))))) gr fit) as sb.
 pose proof (named_offset _ q k d (pi A B) Z (pi A' B') (and_left _ _ _ pv) po) as pi_shift.
 pose proof (and_right _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ r)))) as ov.
 assert (after:forall t t',derives G (seen p n t)->derives G (off q k d t t')->derives G (seen p n' t')).
 { intros t t' old img;exact (ArithmeticFusedPathAnnotation.after_world G w o _ _ _ _ n D d I k Y t t' (size p) mq world0 ltac:(field r0) old img depth ltac:(field room) ltac:(field room) ltac:(field room)). }
 pose proof (after _ _ ltac:(field h) pi_shift) as new_pi.
 pose proof (after u u' ltac:(field h) ltac:(field fv)) as new_arg.
 pose proof (after V V' ltac:(field h) ov) as new_type.
 pose proof (reseat _ p _ _ _ _ _ _ _ _ _ _ (pi A B) (sort (sort_b p)) Z (sort (sort_b p)) r po sb) as pi_req.
 pose proof (ArithmeticFusedIndexedProductEdge.advance_at G p0 (size p) (index_a p) (sort_b p) (index_b p) (sort_b p) l n D A B d I k Y Z (sort (sort_b p)) A' B'
    mq r0 room gr fit vv pi_req paid depth pv) as pi_step.
 apply and_intro.
 - apply and_intro;[field pi_step|apply and_intro].
   + eapply extend;[exact paid|eapply reseat;[exact r|field fv|exact pi_shift]|field h].
   + apply and_intro;[|apply and_intro;[|apply and_intro;[exact new_pi|apply and_intro;assumption]]].
     * eapply extend;[exact paid|eapply reseat;[exact r|field fv|field pv]|field h].
     * eapply extend;[exact paid|eapply reseat;[exact r|exact ov|exact sb]|field h].
 - pose proof (pi_children G q n A B mq ltac:(field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h))))))) as nc.
   eapply (ArithmeticFusedIndexedApplicationSquare.step G q' (ArithmeticFusedFutureGuardedWorld.price w) (cost p) (small_table p) (heads p) (standard p) n k u B V (number p) s u' B' V' s');
   [exact next|field all|field all|field all|field all|exact hk|field prev| |field nc| |field fv|field pv|exact ov|exact so| | |].
   + field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))))).
   + field (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ h)))))).
   + eapply transitive;[exact depth|field room].
   + eapply transitive;[field new_arg|field room].
   + eapply transitive with (t:=ArithmeticWorkerBodyRankOneResult.code o);[|field room];eapply transitive;[apply successor_right,reflexive|].
     eapply transitive;[exact (ArithmeticBinaryConstructors.second_bound G TPi A' B')|field new_pi].
Defined.
End ArithmeticFusedIndexedApplicationVertex.
Print Assumptions ArithmeticFusedIndexedApplicationVertex.named.
