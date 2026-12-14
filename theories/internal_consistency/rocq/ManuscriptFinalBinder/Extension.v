(** Faithful lookup and six-rule context formation in the existing bank.
    Only the decoded fields enter the price of this operation. *)
From Stdlib Require Import List Lia.
From ManuscriptFinalBinder Require Physical Write.
From ManuscriptWholePair Require Walk Schema Request.
From ManuscriptFaithfulBinderUse Require Source.
From ManuscriptFaithfulBinderFunds Require Binders.
From ManuscriptFaithfulBinderWrites Require AtBinder.
From ManuscriptFaithfulBinders Require Endpoint.
From ManuscriptFaithfulReceiver Require Schedule.
From ManuscriptFaithfulMeasured Require Contract.
From ManuscriptDomainChoice Require Domain.
From ManuscriptSourceSix Require TaggerFunction.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptComparisonNodes Require SelectedNode.
From ManuscriptComparisonCases Require CaseContext.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingProgram GradeInduction.
From ManuscriptPassCertificateCost Require Growth.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptChosenClassifier Require Choice.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticTypedSourceApplicationRules ArithmeticEquality ArithmeticTypedSourceTreeViews.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality.
Local Abbreviation t:=Schema.trace.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ext:=(binary GExtend).

Definition full (product:bool)(b:env):=if product then b 9 else b 11.
Definition marks (product:bool)(b:env):=if product then b 10 else b 12.
Local Arguments SelectedNode.tag_rows {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.original_judgment {G W R V H p d C s T x l k a b}.
Local Arguments SelectedNode.premises {G W R V H p d C s T x l k a b}.

Lemma paid_at G c x y (same:derives G(Eq x y))(paid:derives G(Storage.paid c x)):
 derives G(Storage.paid c y).
Proof.
 pose(use:=eq_subst G x y(Storage.paid(shift_term c)(Var 0))same).
 unfold inst in use;rewrite !Growth.paid_sub,!instantiate_shift_term in use;exact(use paid).
Qed.

Lemma chosen G e c v k a b (world:Schema.world G e)(req:derives G(Request.inputs(t e)(e 1)c v))
 (site:Walk.site G e c v(Physical.rule k)a b):
 Source.chosen G k(t e)(e 1)a(Physical.domain k b)(full k b)(marks k b).
Proof.
 pose(point:=Physical.from_site _ _ _ _ _ _ _ world req site).
 assert(tag:derives G(SubjectTags.row(Storage.ceiling(t e 0))(e 1)(Physical.domain k b)(full k b)(marks k b))).
 { destruct k;exact(SelectedNode.tag_rows site 0 _ eq_refl). }
 eapply(ManuscriptFaithfulBinderUse.Source.choose _ _ _ _ _ _ _ _ point);intros J f m x l node saved.
 pose(form:=and_left _ _ _ saved). pose(ready:=and_right _ _ _(and_right _ _ _ form)).
 pose proof(m _ tag)as concrete;unfold SubjectTags.row in concrete;rewrite fact_rename in concrete.
 cbn[map rename_term]in concrete;rewrite TagPackets.ceiling_ren in concrete.
 pose(same:=TaggerFunction.unique _ _ _ _ _ _ _ _ (Agreement.tagger _ _ _ (Source.world node))
   (and_left _ _ _ ready)concrete).
 unfold Source.chosen,Domain.rows;cbn[rename_formula];unfold Depth.tree;rewrite Choice.formed_ren,DepthView.row_ren.
 apply and_intro;[|exact(and_right _ _ _ saved)].
 apply and_intro;[destruct k;exact(and_left _ _ _ form)|].
 apply and_intro;[destruct k;exact(and_left _ _ _(and_right _ _ _ form))|].
 apply and_intro;[exact concrete|].
 apply and_intro;[exact(paid_at _ _ _ _(and_left _ _ _ same)(and_left _ _ _(and_right _ _ _ ready)))|
 exact(paid_at _ _ _ _(and_right _ _ _ same)(and_right _ _ _(and_right _ _ _ ready)))].
Qed.

Lemma prefix_at G t0 tags q R W P V K d C n A D E
 (de:derives G(Eq d n))(ce:derives G(Eq C A))
 (prev:derives G(Contract.context t0 tags q R W P V K d C D E)):
 derives G(Contract.context t0 tags q R W P V K n A D E).
Proof.
 pose(sh:=shift_term).
 pose(use:=eq_subst G d n(Contract.context(act S t0)(sh tags)(sh q)(sh R)(sh W)(sh P)(sh V)(sh K)(Var 0)(sh C)(sh D)(sh E))de).
 pose(next:=eq_subst G C A(Contract.context(act S t0)(sh tags)(sh q)(sh R)(sh W)(sh P)(sh V)(sh K)(sh n)(Var 0)(sh D)(sh E))ce).
 unfold inst,sh in use,next;rewrite !Request.contract_sub,!instantiate_shift_term in use,next.
 unfold Contract.context,Contract.parameters,RoundLogic.mapped,act in use,next;
 rewrite !instantiate_shift_term in use,next. exact(next(use prev)).
Qed.

Theorem same_bank G e c v k a b z q F j (world:Schema.world G e)
 (req:derives G(Request.inputs(t e)(e 1)c v))(site:Walk.site G e c v(Physical.rule k)a b)
 (trace:le G(t e 0)z)(types:le G(v 7)z)(grades:le G(v 8)z)
 (raw_room:le G(Schedule.fee z)(v 15))(six_room:le G(Schedule.fee z)(v 17))
 (typed:derives G(GradeInduction.typed(v 17)(v 18)(a 2)(v 7)(v 8)q(full k b)F j)):
 derives G(And(VariablePremises.wf(v 17)(v 18)(Succ(a 2))(ext(v 7)(full k b))(ext(v 8)(Binders.dom_value k a)))
 (Contract.context(t e)(e 1)(t e 20)(t e 21)(v 15)(v 16)(v 17)(v 18)(a 3)(ext(a 1)(a 4))
  (ext(v 7)(full k b))(ext(v 8)(Binders.dom_value k a)))).
Proof.
 pose(node:=Physical.from_site _ _ _ _ _ _ _ world req site).
 pose(sel:=Domain.selection _ _ _ _ _ _ _ _ _ _ _ (chosen _ _ _ _ _ _ _ world req site)).
 pose(banks:=Write.banks req). pose(raw:=and_left _ _ _ banks).
 pose(six:=and_left _ _ _(and_right _ _ _ banks)).
 pose(number:=CaseContext.number _ _ _ _ _(SelectedNode.premises site)).
 destruct(AtBinder.with_children G z(t e)(e 1)(a 0)(a 1)(a 4)(a 2)(v 15)(v 16)(v 17)(v 18)(v 7)(v 8)
  (full k b)(Binders.dom_value k a) world sel number raw six trace types grades raw_room six_room
  (v 15)(v 16)(v 17)(v 18)q F j raw six typed)as [receiver children].
 pose proof(SelectedNode.original_judgment site)as eq;rewrite SelectedNode.judgment in eq.
 destruct(ArithmeticTypedSourceApplicationRules.tj_fields _ _ _ _ _ _ _ _ _ eq)as [d [C _]].
 pose(pre:=and_left _ _ _(and_right _ _ _(and_right _ _ _ req))).
 pose(base:=and_right _ _ _(and_right _ _ _ pre)).
 apply and_intro;[exact children|].
 eapply(Endpoint.at_node _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ world(Source.parent node)
  (Source.location node)(Source.guard node)(Source.domain node)receiver);[|exact sel].
 exact(prefix_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _(symmetry _ _ _ d)(symmetry _ _ _ C)base).
Qed.
Print Assumptions chosen.
Print Assumptions same_bank.
