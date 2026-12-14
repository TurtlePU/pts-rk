(** Choose the hidden product and residual offsets from the previous
    vertex, then open both node views on the actual application edge. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticEquality ArithmeticDiscreteOrder ArithmeticClauseFormula ArithmeticFormulaActions ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticOffsetSubstitutionWitnesses
 ArithmeticOffsetShiftNodeView ArithmeticTypingOffsetParameters ArithmeticTypingOffsetOrigin ArithmeticTypingOffsetModels ArithmeticTypingOffsetReamount
 ArithmeticTypingOffsetSetup ArithmeticTypingOffsetTransport ArithmeticFusedFutureInsertionBinder ArithmeticFusedFutureGuardedWorld ArithmeticFusedGradedPaths
 ArithmeticFusedJointPathLambda ArithmeticFusedJointPathTransport ArithmeticFusedPathAnnotation ArithmeticFusedZeroFrameWitnesses ArithmeticFusedIndexedProductPath
 ArithmeticFusedBinderOffsets ArithmeticFusedIndexedApplicationPathSyntax ArithmeticFusedIndexedApplicationVertex.
Module ArithmeticFusedIndexedApplicationAdvance.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move.
Local Abbreviation ren:=ArithmeticFusedIndexedApplicationVertex.ren.
Local Abbreviation joint:=ArithmeticFusedIndexedApplicationVertex.joint.
Local Abbreviation world p:=(ArithmeticFusedJointPathLambda.world (joint p)).
Local Abbreviation core p:=(ArithmeticFusedFutureGuardedWorld.core (world p)).
Local Abbreviation off:=ArithmeticTypingOffsetOrigin.offset.
Local Abbreviation app:=(binary TApp). Local Abbreviation pi:=(binary TPi).
Local Abbreviation room:=ArithmeticFusedIndexedApplicationVertex.resources. Local Abbreviation vertex:=ArithmeticFusedIndexedApplicationVertex.vertex.
Local Abbreviation value:=ArithmeticFusedIndexedApplicationPathSyntax.value.
Local Abbreviation view tag q k d a b z x y:=(ArithmeticOffsetShiftNodeView.point tag (ArithmeticTypingOffsetParameters.offset_table q)
 (Succ (ArithmeticTypingOffsetParameters.offset_bound q)) k d a b z x y).
Local Abbreviation vv f v:=(fun i=>rn f (v i)).
Local Ltac field h:=first [exact h|exact (and_left _ _ _ h)|let z:=constr:(and_right _ _ _ h) in field z].
Local Ltac moved h act f go:=let h':=fresh in pose proof (go _ h) as h';rewrite act in h';exact h'.
(** The assignment consists of the old vertex, then the observed insertion:
    cost, depth, context, head, argument, domain, codomain, classifier, raw
    classifier, amount, insertion table, cutoff, new context, term and type. *)
Definition input p (v:nat->term):=And (room p)
 (And (vertex p (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8))
 (And (ArithmeticFusedJointPathTransport.query (joint p) (v 1) (v 2) (app (v 3) (v 4)) (v 7) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14))
 (And (Le (Add (v 0) (v 9)) (ArithmeticFusedFutureGuardedWorld.reach (world p)))
 (Le (Add (v 1) (v 9)) (ArithmeticFusedJointPathLambda.width0 (joint p)))))).
Definition result p (v:nat->term):=value p (Add (v 0) (v 9)) (Add (v 1) (v 9)) (v 12) (v 13) (v 14).
Lemma input_ren p v f:rename_formula f (input p v)=input (ren f p) (vv f v).
Proof. unfold input;cbn [rename_formula];rewrite ArithmeticFusedIndexedApplicationPathSyntax.resources_ren,
 ArithmeticFusedIndexedApplicationPathSyntax.vertex_ren,ArithmeticFusedJointPathTransport.query_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma result_ren p v f:rename_formula f (result p v)=result (ren f p) (vv f v).
Proof. apply ArithmeticFusedIndexedApplicationPathSyntax.value_ren. Qed.
Definition choose G q k d t goal (r:derives G (ArithmeticOffsetSubstitutionWitnesses.one (ArithmeticTypingOffsetParameters.substitutions q) k d t))
 (take:forall H f,mv G H f->forall u,derives H (off (ArithmeticTypingOffsetParameters.rename_parameters f q) (rn f k) (rn f d) (rn f t) u)->
 derives H (rename_formula f goal)):derives G goal.
Proof. unfold ArithmeticOffsetSubstitutionWitnesses.one in r;eapply ex_elim;[exact r|].
 eapply (take _ S);[intros F h;apply under;exact (renaming _ _ S h)|eapply and_right;apply here]. Defined.
Definition open_node G tag q k d a b z goal (m:derives G (ArithmeticTypingOffsetSetup.conditions q))
 (row:derives G (off q k d (binary (ArithmeticBinaryConstructors.tag tag) a b) z))
 (take:forall H f,mv G H f->forall x y,derives H (view tag (ArithmeticTypingOffsetParameters.rename_parameters f q) (rn f k) (rn f d)
 (rn f a) (rn f b) (rn f z) x y)->derives H (rename_formula f goal)):derives G goal.
Proof. pose proof (ArithmeticFusedBinderOffsets.view G tag q k d a b z m row) as block.
 unfold ArithmeticOffsetShiftNodeView.result in block;eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact block];unfold ArithmeticQuantifierBlocks.raise.
 eapply (take _ (fun i=>2+i) (ArithmeticFusedZeroFrameWitnesses.raised 2 _ G _) (Var 1) (Var 0));apply here. Defined.
Definition bound G q k d t u (h:derives G (off q k d t u)):derives G (Le u (ArithmeticTypingOffsetParameters.offset_bound q)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (field_bound G _ _ Shift [k;d;t;u] 3 h). Defined.
Definition children G p (v:nat->term) s Z f u A B (q:=core p)
 (base:derives G (input p v)) (raw:derives G (off q (v 11) (v 9) (v 8) s))
 (ps:derives G (off q (v 11) (v 9) (pi (v 5) (v 6)) Z))
 (av:derives G (view ArithmeticBinaryConstructors.AppNode q (v 11) (v 9) (v 3) (v 4) (v 13) f u))
 (pv:derives G (view ArithmeticBinaryConstructors.PiNode q (v 11) (v 9) (v 5) (v 6) Z A B)):
 derives G (result p v).
Proof.
 eapply (ArithmeticFusedIndexedApplicationPathSyntax.package G p _ _ _ _ _ f u A B s).
 - eapply bound;exact (and_left _ _ _ (and_right _ _ _ av)).
 - eapply bound;exact (and_right _ _ _ (and_right _ _ _ av)).
 - eapply bound;exact (and_left _ _ _ (and_right _ _ _ pv)).
 - eapply bound;exact (and_right _ _ _ (and_right _ _ _ pv)).
 - eapply bound;exact raw.
 - apply and_intro;[field av|].
   eapply (ArithmeticFusedIndexedApplicationVertex.named G p (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8)
 (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) f u Z A B s);first [assumption|field base].
Defined.
Definition with_subject G p (v:nat->term) s Z f u (q:=core p)
 (base:derives G (input p v)) (raw:derives G (off q (v 11) (v 9) (v 8) s))
 (ps:derives G (off q (v 11) (v 9) (pi (v 5) (v 6)) Z))
 (av:derives G (view ArithmeticBinaryConstructors.AppNode q (v 11) (v 9) (v 3) (v 4) (v 13) f u)):
 derives G (result p v).
Proof.
 eapply (open_node G ArithmeticBinaryConstructors.PiNode q (v 11) (v 9) (v 5) (v 6) Z);[field (and_left _ _ _ (and_left _ _ _ base))|exact ps|].
 intros H g go A B pv;rewrite result_ren.
 eapply (children H (ren g p) (vv g v) (rn g s) (rn g Z) (rn g f) (rn g u) A B);
 [moved base input_ren g go|moved raw ArithmeticTypingOffsetOrigin.offset_rename g go| |moved av ArithmeticOffsetShiftNodeView.point_rename g go|exact pv].
 pose proof (go _ ps) as pp;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in pp;exact pp.
Defined.
Definition with_product G p (v:nat->term) s Z (q:=core p)
 (base:derives G (input p v)) (raw:derives G (off q (v 11) (v 9) (v 8) s))
 (ps:derives G (off q (v 11) (v 9) (pi (v 5) (v 6)) Z)):derives G (result p v).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ base))) as req.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_left _ _ _ (and_left _ _ _ req)))) as ao.
 eapply (open_node G ArithmeticBinaryConstructors.AppNode q (v 11) (v 9) (v 3) (v 4) (v 13));
 [field (and_left _ _ _ (and_left _ _ _ base))|exact ao|].
 intros H g go f u av;rewrite result_ren.
 eapply (with_subject H (ren g p) (vv g v) (rn g s) (rn g Z) f u);
 [moved base input_ren g go|moved raw ArithmeticTypingOffsetOrigin.offset_rename g go| |exact av].
 pose proof (go _ ps) as pp;rewrite ArithmeticTypingOffsetOrigin.offset_rename,ArithmeticBinaryConstructors.binary_rename in pp;exact pp.
Defined.
Definition with_raw G p (v:nat->term) s (q:=core p) (base:derives G (input p v))
 (raw:derives G (off q (v 11) (v 9) (v 8) s)):derives G (result p v).
Proof.
 pose proof (and_left _ _ _ (and_right _ _ _ base)) as old;pose proof (and_left _ _ _ old) as term.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ base))) as req.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ req))) as w.
 pose proof (ArithmeticFusedPathAnnotation.offset_at_world G (world p) (v 1) (v 2) (v 9) (v 10) (v 11) (v 12) (pi (v 5) (v 6))
 ltac:(field (and_left _ _ _ (and_left _ _ _ base))) w
 ltac:(field (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ term))))))) as found.
 eapply (choose G q _ _ _ _ found);intros H g go Z ps;rewrite result_ren.
 eapply (with_product H (ren g p) (vv g v) (rn g s) Z);
 [moved base input_ren g go|moved raw ArithmeticTypingOffsetOrigin.offset_rename g go|rewrite ArithmeticBinaryConstructors.binary_rename in ps;exact ps].
Defined.
Definition advance G p (v:nat->term) (q:=core p) (base:derives G (input p v)):derives G (result p v).
Proof.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ base))) as mq.
 pose proof (and_left _ _ _ (and_right _ _ _ base)) as old;pose proof (and_right _ _ _ old) as sq.
 pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ base))) as req.
 pose proof (and_left _ _ _ (and_left _ _ _ (and_left _ _ _ req))) as w.
 pose proof (ArithmeticFusedFutureInsertionBinder.admissible G q (v 9) (v 10) (v 1) (v 2) (v 11) (v 12) mq (and_right _ _ _ w)) as real.
 pose (q':=ArithmeticTypingOffsetReamount.at_amount q (v 9) (v 10)).
 pose proof (ArithmeticTypingOffsetTransport.cutoff G q' _ _ _ _ real ltac:(field (and_right _ _ _ w))) as hk.
 pose proof (ArithmeticOffsetSubstitutionWitnesses.construct_one G (ArithmeticTypingOffsetParameters.substitutions q) (v 1) (v 11) (v 9) (v 8)
 (ArithmeticTypingOffsetModels.substitution_conditions _ _ mq) (ArithmeticTypingOffsetModels.amount_input_bound _ _ real) hk
 (ArithmeticTypingOffsetModels.scope_input_fact _ _ Scope _ mq (ArithmeticTypingOffsetModels.old_scope_fact _ _ Scope _ mq ltac:(field sq)))) as found.
 eapply (choose G q _ _ _ _ found);intros H g go s raw;rewrite result_ren.
 eapply (with_raw H (ren g p) (vv g v) s);[moved base input_ren g go|exact raw].
Defined.
End ArithmeticFusedIndexedApplicationAdvance.
Print Assumptions ArithmeticFusedIndexedApplicationAdvance.advance.
