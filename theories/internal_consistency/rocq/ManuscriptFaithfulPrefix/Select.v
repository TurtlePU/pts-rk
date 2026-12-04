From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticScopeCarrier ArithmeticTermTowerBounds ArithmeticTypedSourceTreeViews ArithmeticArgumentPruning ArithmeticModelCarrier.
From ManuscriptFormationOffer Require Measured.
From ManuscriptFormationOperator Require Reserve Carriers.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptLookupExtension Require Receiver.
From ManuscriptLookupFull Require Rows Carry.
From ManuscriptSourceTyping Require Faithful.
From ManuscriptArithmeticElaboration Require Classifier SourceGrade.
From ManuscriptArithmeticDecoration Require TagInduction TagInductionRules SubjectTags TagPackets Storage.
From ManuscriptFaithfulPrefix Require Fixed.
From ManuscriptObservationCost Require Import BoundedWalk.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation U:=(unary TSort).
Local Abbreviation rr W R op xs:=(fact R(Succ W)op xs).
Local Abbreviation raw W R:=(model W R(Succ W)).
Definition models(e:env):=And(raw(e 0)(e 1))(And(Depth.model(Workspace.price(e 0))(e 2))(And(Rows.tags(e 0)(e 3))
 (And(raw(e 4)(e 5))(And(Depth.model(e 6)(e 7))(And(Rows.tags(e 4)(e 8))
 (And(Le(ArithmeticScopeCarrier.scope_limit(e 0))(e 4))(Le(Workspace.price(e 0))(e 6)))))))).
Lemma moved e f:rename_formula f(models e)=models(act f e).
Proof. unfold models,Rows.tags;cbn [rename_formula];rewrite !model_rename,!Depth.model_ren,!TagInductionRules.model_ren,
 ArithmeticScopeCarrier.scope_limit_rename;unfold Workspace.price;rewrite ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.
Local Ltac field h:=first[exact h|exact(and_left _ _ _ h)|let k:=constr:(and_right _ _ _ h)in field k].
Local Ltac carry r m n:=pose proof(m _ r)as n;rewrite fact_rename in n;cbn [map rename_term]in n;
 rewrite ?ArithmeticTypedSourceTreeViews.tj_rename,?ArithmeticArgumentPruning.unary_rename in n.
Local Ltac height r m n:=pose proof(m _ r)as n;unfold Depth.tree in n;rewrite DepthView.row_ren in n;unfold Workspace.price in n;rewrite ArithmeticTermTowerBounds.iterate_rename in n.
Lemma tagged G e u p h x l (bank:derives G(models e))
 (tree:derives G(rr(e 0)(e 1)Tree[p;tj(e 9)(e 10)(e 11)(U u)]))
 (ht:derives G(Depth.tree(Workspace.price(e 0))(e 2)p h))(paid:derives G(Le h(e 12)))
 (tag:derives G(TagPackets.ready_formula(e 0)(e 3)p x l)):
 derives G(Fixed.packet e).
Proof.
 pose(fee:=(ltac:(field bank)):derives G(Le(ArithmeticScopeCarrier.scope_limit(e 0))(e 4))).
 pose(rank:=SourceGrade.from_formation G(e 0)(e 1)(e 4)(e 5)p _ _ _ u ltac:(field bank)ltac:(field bank)fee tree).
 eapply(Classifier.with_value _ _ _ _ _ rank);intros J f m g num;rewrite Fixed.moved.
 pose proof(m _ bank)as mb;rewrite moved in mb;carry tree m tr;height ht m hh.
 pose proof(m _ tag)as selected;rewrite TagPackets.formula_ren in selected.
 pose(fit:=ArithmeticScopeCarrier.carrier_bound _ _ _ (ltac:(field mb):derives J(Le(ArithmeticScopeCarrier.scope_limit(rn f(e 0)))(rn f(e 4))))).
 apply(Fixed.put J(act f e)(rn f u)(rn f p)(rn f h)(rn f x)(rn f l)g).
 - apply and_intro;[exact(and_intro _ _ _ tr(and_intro _ _ _ hh(m _ paid)))|apply and_intro;[field mb|exact selected]].
 - apply and_intro;[eapply ArithmeticModelCarrier.original_fact;[exact fit|field mb|field mb|exact tr]|].
   exact(and_intro _ _ _ num(Carry.ready _ _ _ _ _ _ _ _ fit ltac:(field mb)ltac:(field mb)selected)).
 - eapply Carriers.height;[field mb|field mb|field mb|exact hh].
Qed.
Theorem at_board G e (bank:derives G(models e))(stage:derives G(Reserve.typed(e 0)(e 9)(e 10)(e 11)(e 12))):
 derives G(Fixed.packet e).
Proof.
 eapply(Receiver.packet _ _ _ _ _ _ _ _ _ ltac:(field bank)ltac:(field bank)stage).
 intros J f m u p h tree ht paid;rewrite Fixed.moved.
 pose proof(m _ bank)as mb;rewrite moved in mb.
 pose(pkt:=TagInduction.typing J _ _ (rn f(e 3))p _ _ _ _ (ltac:(field mb))(ltac:(field mb))tree).
 eapply(TagPackets.open_packet _ _ _ _ _ pkt);intros I g more x l tags;rewrite Fixed.moved.
 pose proof(more _ mb)as M;rewrite moved in M;carry tree more tr;height ht more hh.
 destruct tags as [row dx dl].
 exact(tagged I(act g(act f e))(rn g u)(rn g p)(rn g h)x l M tr hh(more _ paid)
 (and_intro _ _ _ row(and_intro _ _ _ dx dl))).
Qed.
Print Assumptions at_board.
