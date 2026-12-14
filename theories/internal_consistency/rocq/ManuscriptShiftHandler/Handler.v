(** All six observations for the original measured replay.  The product's
    stored grade digits are forced by the actual two issued formation ports. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
From ManuscriptFormationGraph Require TaggedReplay RuleGraph CutClause CutBranches CutPlan.
From ManuscriptShiftNodes Require Node Endpoint.
From ManuscriptShiftInduction Require Replay Selected Emit Walk.
From ManuscriptShiftSchema Require Schema Models.
From ManuscriptShiftChoice Require Binder.
From ManuscriptShiftHandler Require Context Slots Observe.
From ManuscriptArithmeticDecoration Require SubjectTags.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions SubjectTags.
Local Abbreviation rn:=rename_term.
Local Abbreviation op_of:=TaggedReplay.instruction.
Lemma seal G e op a b ps qs (base:Context.facts G e op a b ps qs):
 Emit.node G Schema.K e(op_of op)a b ps qs.
Proof.
 unfold Emit.node,Selected.link;apply imp_intro;apply under.
 apply Schema.put;intros J f m w fit q;rewrite !Emit.digit_ren,!CutClause.label_ren in q.
 exact(Observe.read _ _ _ _ _ _ _ w(Context.move _ _ _ _ _ _ _ _ _ m base)q).
Qed.
Lemma rank G e v s op a ps b (site:Replay.site G Models.X e v s(op_of op)a ps)
 (ports:Replay.ports G e v(op_of op)a ps b):Endpoint.retained G op a b.
Proof.
 destruct op;try exact tt.
 pose(geom:=and_left _ _ _(Replay.ambient site));pose(src:=and_left _ _ _(and_left _ _ _(Replay.setup site))).
 pose(nums:=and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom)))).
 exact(Binder.ranks _ _ _ product_case _ _ _ (left eq_refl)src(and_right _ _ _ nums)(Replay.children site)ports).
Qed.
Theorem at_rule op:Replay.handler Schema.K Models.X(op_of op).
Proof.
 intros G e v s a ps b t site step judgment fits guards checks ports.
 pose(rs:=rank _ _ _ _ _ _ _ _ site ports).
 intros J f qs m len links written tree.
 pose(moved:=Replay.move _ _ _ _ _ _ _ _ _ _ m site).
 pose(tab:=Replay.setup moved);pose(src:=and_left _ _ _(and_right _ _ _ tab));pose(dst:=and_left _ _ _(and_left _ _ _ tab)).
 pose(geom:=and_left _ _ _(Replay.ambient moved));pose(wb:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _(and_right _ _ _ geom))))).
 pose(bq:=and_left _ _ _(and_right _ _ _(and_right _ _ _(and_left _ _ _ tab)))).
 pose(inc:=transitive _ _ _ _ wb(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 _ _)bq)).
 pose proof(Replay.extra moved)as X;rewrite Models.applied in X.
 pose proof(Replay.arity moved)as old;rewrite Slots.length_kids in old,len.
 apply(seal J(act f e)op(act f a)(act f b)(map(rn f)ps)qs).
 exact(Context.Facts _ _ _ _ _ _ _ old len X src dst inc(Replay.guard moved)(Context.ranks_move _ _ _ _ _ _ m rs)
 (Slots.collect _ _ _ _ _ _ _ _ old(Replay.children moved)written links)).
Qed.
Theorem all : Walk.observations Schema.K Models.X.
Proof. exact at_rule. Qed.
Print Assumptions at_rule.
Print Assumptions all.
