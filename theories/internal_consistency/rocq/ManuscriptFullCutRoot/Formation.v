(** Execute the two-mode observation from the physical family and operand.
    The same reconstructed proof supplies its depth and its full result. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticFormulaActions ArithmeticTermTowerBounds.
From ManuscriptFullCutRoot Require Entrance Answer Readback.
From ManuscriptFullCutWalk Require Walk Site.
From ManuscriptFullCutObserver Require Schema.
From ManuscriptShiftSchema Require Schema.
From ManuscriptShiftInduction Require Selected.
From ManuscriptArithmeticDecoration Require TagInductionRules TagPackets SubjectTags.
From ManuscriptLookupFull Require Rows.
From ManuscriptFormationHeight Require Depth.
From ManuscriptFormationGraph Require CutCodomain CutRequests CutBranches CutCollect.
From ManuscriptFundedEntrance Require Original.
From ManuscriptFundedFrame Require Frame.
From ManuscriptFundedReplay Require Inputs.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation row W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation le G n m:=(derives G(Le n m)).
Definition observation (mode:bool):=if mode then ManuscriptFullCutObserver.Schema.K else ManuscriptShiftSchema.Schema.K.
Lemma small mode:bounded(observation mode).
Proof. destruct mode;[apply ManuscriptFullCutObserver.Schema.bounded_K|apply ManuscriptShiftSchema.Schema.bounded_K]. Qed.

Definition worker X:=forall G e v s,
 derives G(subst_formula e X)->derives G(Inputs.ambient e)->derives G(CutBranches.setup e)->
 CutRequests.fit G e v->derives G(CutState.ready Frame.rel true e v s)->
 derives G(Selected.answer ManuscriptFullCutObserver.Schema.K e(v 0)(v 1)(v 3)s).

Definition from_observations X (handlers:Walk.observations observation X):worker X:=
 fun G e v s=>Walk.run G observation X true e v s small handlers.

Theorem run G X W R V H Q S b cap q d D A ds u B g U K extra c h y n full marks b0 bm
 (e:=Entrance.window W R V H Q S b cap q d D A ds u B g U K extra)
 (worker_at:worker X)(tables:derives G(subst_formula e X))
 (raw:derives G(model W R(Succ W)))(fund:derives G(CutCollect.available e))(ambient:derives G(Inputs.ambient e))
 (operand:derives G(row W R Tree[q;tj d D u A]))(family:derives G(row W R Tree[c;CutCodomain.old e]))
 (measured:derives G(Depth.tree V H c h))(sub:derives G(row W R Substitute[Zero;u;B;y]))
 (paid:le G(CutCodomain.root_cost q h)cap)(tagger:derives G(Rows.tags Q(e 22)))
 (left:derives G(ManuscriptFullCutObserver.Schema.tag e true c b0 bm))
 (arg:derives G(ManuscriptFullCutObserver.Schema.tag e true q full marks))
 (dn:derives G(row W R Natural[d;n]))(sn:derives G(row W R Natural[ds;Succ n])):
 derives G(Answer.result e(CutCodomain.dest e y)(CutCodomain.root_cost q h)full b0).
Proof.
 pose(fees:=and_left _ _ _(and_right _ _ _ ambient)).
 pose(width:=transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 1024 G W)(and_left _ _ _ fees)).
 pose(rooms:=and_right _ _ _(and_right _ _ _ fund)).
 pose(inc:=transitive _ _ _ _ width(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 256 G b)(and_left _ _ _ rooms))).
 pose(capQ:=transitive _ _ _ _ paid(and_left _ _ _(and_right _ _ _(and_right _ _ _ rooms)))).
 eapply(Entrance.from_trees G W R V H Q S b cap q d D A ds u B g U K extra c h y _ raw fund width operand family measured sub paid).
 intros J f m p ee v setup fits ready. rewrite Answer.moved,CutCodomain.dest_ren.
 pose proof(m _ tables)as ext;rewrite ArithmeticFormulaActions.rename_subst_formula in ext.
 pose proof(m _ ambient)as pay;rewrite ManuscriptFullCutWalk.Site.ambient_ren in pay.
 pose(answer:=worker_at J ee v(rn f(CutCodomain.root_cost q h)) ext pay setup fits ready).
 pose proof(m _ (and_left _ _ _ fund))as dst;rewrite model_rename in dst.
 pose proof(m _ tagger)as model;unfold Rows.tags in model;rewrite TagInductionRules.model_ren in model.
 pose proof(m _ family)as body;rewrite fact_rename in body;cbn [map]in body;rewrite CutCodomain.old_ren in body.
 pose proof(m _ left)as tags;pose proof(m _ arg)as operand_tag.
 unfold ManuscriptFullCutObserver.Schema.tag,SubjectTags.row in tags,operand_tag;
 rewrite fact_rename in tags,operand_tag;cbn [map rename_term]in tags,operand_tag;rewrite TagPackets.ceiling_ren in tags,operand_tag.
 pose proof(m _ dn)as num;pose proof(m _ sn)as next;rewrite fact_rename in num,next.
 exact(Readback.from_answer J ee _ _ _ _ _ _ _ _ (m _ inc)(m _ capQ)dst model body tags operand_tag num next answer).
Qed.
Print Assumptions run.
