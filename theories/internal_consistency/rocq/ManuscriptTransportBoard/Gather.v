(** Open all three original certificates before returning to the client's
    trace. The codomain comparison sees one renaming of its source rows. *)
From Stdlib Require Import List.
From ManuscriptTransportBoard Require Boards Prepared.
From ManuscriptMeasuredRebase Require Public Insertion Converted Endpoint.
From ManuscriptFormationGraph Require CutState MeasuredRow GraftBudget.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticDecoration Require TagPackets RuleStorage.
From ManuscriptShiftSchema Require Schema.
From ManuscriptShiftNodes Require Space.
From ManuscriptShiftAllocator Require Receiver.
From ManuscriptCutOffset Require Bank Actions Hidden.
From ManuscriptFundedBoard Require Board.
From ManuscriptMeasuredRoot Require Start Root.
From ManuscriptFormationHeight Require Depth.
From ManuscriptSourceSix Require VariableSelection.
From ManuscriptChangedDomain Require Newest.
From ManuscriptObservationCost Require Import BoundedWalk.
From PTSrk.SelfConsistency Require Import ArithmeticPairEnvelope ArithmeticOffsetSubstitutionSetup ArithmeticOffsetShiftProgram ArithmeticTermTowerBounds ArithmeticDomainSyntax ArithmeticTypedSourceTreeViews ArithmeticBinaryConstructors.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation fee:=ManuscriptMeasuredRebase.Endpoint.fee.
Local Abbreviation W:=Workspace.price.
Lemma offset_ren f w q s v:
 ArithmeticOffsetSubstitutionSetup.rename_parameters f(Bank.instance w q s v)=Bank.instance(rn f w)(rn f q)(rn f s)(act f v).
Proof. exact(Hidden.bank_ren(fun i=>match i with 1=>w|5=>q|_=>s end)v f). Qed.
Lemma move G J f B R V H a d c h x t y u ca cb s r v(m:mv G J f)
 (D:Prepared.supply G B R V H a d c h x t y u ca cb s r v):
 Prepared.supply J(rn f B)(rn f R)(rn f V)(rn f H)(act f a)(rn f d)(rn f c)(rn f h)
  (rn f x)(rn f t)(rn f y)(rn f u)(rn f ca)(rn f cb)(act f s)(act f r)(act f v).
Proof.
 destruct D as [D one two aux l r0 both].
 pose proof(m _ one)as fst;rewrite Boards.first_ren in fst.
 pose proof(m _ two)as snd;rewrite Boards.second_ren in snd.
 pose proof(m _ aux)as bank;rewrite ArithmeticOffsetSubstitutionSetup.conditions_rename,offset_ren,Public.q_ren in bank.
 unfold W in fst,snd,bank;rewrite ArithmeticTermTowerBounds.iterate_rename in fst,snd,bank.
 exact(Prepared.Supply _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (act f s)(act f r)(act f v)
   (Public.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m D)fst snd bank(m _ l)(m _ r0)(m _ both)).
Qed.
Definition joined G J K f g(m:mv G J f)(n:mv J K g):mv G K(fun i=>g(f i)).
Proof. intros A p;pose proof(n _ (m _ p))as q;rewrite ArithmeticDomainSyntax.rename_formula_comp in q;exact q. Defined.
Lemma operand_ren a f:rn f(Converted.operand a)=Converted.operand(act f a).
Proof. unfold Converted.operand;rewrite ArithmeticTypedSourceTreeViews.tj_rename,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma label_ren a y u f:rn f(Insertion.label a y u)=Insertion.label(act f a)(rn f y)(rn f u).
Proof. unfold Insertion.label;rewrite ArithmeticTypedSourceTreeViews.tj_rename,!ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma vr_ren B ca f:rn f(Public.V' B ca)=Public.V'(rn f B)(rn f ca).
Proof. unfold Public.V',W;rewrite Board.v_ren,ArithmeticTermTowerBounds.iterate_rename;reflexivity. Qed.

Record selected G B R a d c h (x t:term) y u ca (s:env) cu hu p hp full labels raised marks : Type := Selected {
 lookup:derives G(fact(s 0)(Succ(Public.Q B ca))Tree[cu;Converted.operand a]);
 height:derives G(Depth.tree(Public.V' B ca)(s 1)cu hu);
 lookup_fee:le G hu(Converted.height a d);
 before:derives G(TagPackets.ready_formula(W B)(s 3)c full labels);
 body:derives G(CutState.stored(Prepared.lift B R a ca s)(Insertion.label a y u)p hp);
 body_fee:le G hp(Insertion.ceiling a h);
 after:derives G(TagPackets.ready_formula(Public.Q B ca)(s 4)p raised marks);
 offset:derives G(Schema.edge(Prepared.lift B R a ca s)(Succ Zero)(Succ Zero)full raised)
}.
Definition use G B R V H a d c h x t y u ca cb Z:=forall J f,mv G J f->forall s r v cu hu p hp full labels raised marks,
 Prepared.supply J(rn f B)(rn f R)(rn f V)(rn f H)(act f a)(rn f d)(rn f c)(rn f h)
   (rn f x)(rn f t)(rn f y)(rn f u)(rn f ca)(rn f cb)s r v->
 selected J(rn f B)(rn f R)(act f a)(rn f d)(rn f c)(rn f h)(rn f x)(rn f t)(rn f y)(rn f u)(rn f ca)
   s cu hu p hp full labels raised marks->derives J(rename_formula f Z).

Lemma ready G w t c full labels (tag:RuleStorage.ready G w t c full labels):
 derives G(TagPackets.ready_formula w t c full labels).
Proof. destruct tag;apply and_intro;[assumption|apply and_intro;assumption]. Qed.

(** These equalities only inspect the physical registers used by stored and
    edge. They keep the observation on its selected key across openings. *)
Definition saved B ca (s:env) j p k:=And
 (ArithmeticPairEnvelope.envelope(GraftBudget.budget(Workspace.price(Board.b(W B)))k)p)
 (And(fact(s 0)(Succ(Public.Q B ca))Tree[p;j])(Depth.tree(Public.V' B ca)(s 1)p k)).
Lemma saved_after G B R a ca s f j p k
 (row:derives G(CutState.stored(act f(Prepared.lift B R a ca s))j p k)):
 derives G(saved(rn f B)(rn f ca)(act f s)j p k).
Proof.
 change(derives G(And(ArithmeticPairEnvelope.envelope(GraftBudget.budget(Workspace.price(rn f(Board.b(W B))))k)p)
  (And(fact(rn f(s 0))(Succ(rn f(Public.Q B ca)))Tree[p;j])(Depth.tree(rn f(Public.V' B ca))(rn f(s 1))p k))))in row.
 unfold Board.b,W in row;rewrite !ArithmeticTermTowerBounds.iterate_rename,Public.q_ren,vr_ren in row;exact row.
Qed.
Lemma raised_after G B R a ca s f full raised
 (edge:derives G(Schema.edge(act f(Prepared.lift B R a ca s))(Succ Zero)(Succ Zero)full raised)):
 derives G(ArithmeticOffsetShiftProgram.fact(rn f(s 5))
  (Succ(Space.width(W(rn f B))(Public.Q(rn f B)(rn f ca))))(Succ Zero)(Succ Zero)full raised).
Proof.
 change(derives G(ArithmeticOffsetShiftProgram.fact(rn f(s 5))
  (Succ(rn f(Space.width(W B)(Public.Q B ca))))(Succ Zero)(Succ Zero)full raised))in edge.
 rewrite Receiver.width_ren,Public.q_ren in edge;unfold W in edge;rewrite ArithmeticTermTowerBounds.iterate_rename in edge;exact edge.
Qed.

Theorem from_inputs G B R V H a d c h x t y u ca cb Z
 (D:Public.inputs G B R V H a d c h x t y u)
 (left:le G(Insertion.ceiling a h)ca)(right:le G(Converted.height a d)ca)
 (total:le G(fee a d h)cb)(go:use G B R V H a d c h x t y u ca cb Z):derives G Z.
Proof.
 apply(Prepared.from_inputs _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ D left right total).
 intros J f m s r v base.
 pose(orig:=Prepared.original(Prepared.rows base)(Prepared.first base)).
 eapply(TagPackets.open_packet _ _ _ _ _ orig);intros I g mg full labels present.
 pose(first:=move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mg base).
 pose(candidate:=Prepared.operand(Prepared.rows first)(Prepared.first first)(Prepared.offsets first)(Prepared.lookup_height first)).
 eapply(MeasuredRow.take _ _ _ _ _ _ _ _ candidate);intros K k cu hu mk lookup height paid.
 pose(second:=move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mk first).
 pose proof(mk _ (ready _ _ _ _ _ _ present))as old.
 rewrite TagPackets.formula_ren in old.
 unfold W in old;rewrite !ArithmeticTermTowerBounds.iterate_rename in old.
 eapply(Prepared.run_lift(Prepared.rows second)(Prepared.first second)(Prepared.offsets second)
    (Prepared.shift_height second) _ _ _ (and_left _ _ _ old)).
 intros N l ml p hp raised marks stored hfit after edge.
 pose(final:=move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ml second).
 pose(j:=fun i=>l(k(g(f i)))). pose(b:=fun i=>l(k(g i))).
 pose(link:=joined _ _ _ _ _ (joined _ _ _ _ _ (joined _ _ _ _ _ m mg)mk)ml).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 apply(go N j link (act l(act k(act g s)))(act l(act k(act g r)))(act l(act k(act g v)))(rn l cu)(rn l hu)p hp(rn l(rn k full))(rn l(rn k labels))raised marks).
 - constructor.
   + exact(Public.move _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ link D).
   + pose proof(Prepared.first final)as z;
     rewrite !ArithmeticEquality.rename_term_comp in z;exact z.
   + pose proof(Prepared.second final)as z;
     rewrite !ArithmeticEquality.rename_term_comp in z;exact z.
   + pose proof(Prepared.offsets final)as z;
     rewrite !ArithmeticEquality.rename_term_comp in z;exact z.
   + exact(link _ left).
   + exact(link _ right).
   + exact(link _ total).
 - constructor.
   + pose proof(ml _ lookup)as q;rewrite fact_rename in q;cbn [map rename_term]in q.
     change(derives N(fact (rn l(rn k(act g s 0))) (Succ(rn l(rn k(Public.Q(rn g(rn f B))(rn g(rn f ca)))))) Tree[rn l cu;rn l(rn k(Converted.operand(act g(act f a))))]))in q.
     rewrite !Public.q_ren,!operand_ren in q. unfold Converted.operand,act in q;cbv beta in q;
     rewrite !ArithmeticEquality.rename_term_comp in q;unfold act,j;cbv beta;rewrite ?ArithmeticEquality.rename_term_comp;exact q.
   + pose proof(ml _ height)as q;unfold Depth.tree,Depth.row in q;rewrite fact_rename in q;cbn [map rename_term]in q.
     change(derives N(Depth.tree(rn l(rn k(Public.V'(rn g(rn f B))(rn g(rn f ca)))))(rn l(rn k(act g s 1)))(rn l cu)(rn l hu)))in q.
     rewrite !vr_ren in q;unfold act in q;cbv beta in q;rewrite !ArithmeticEquality.rename_term_comp in q;unfold act,j;cbv beta;rewrite ?ArithmeticEquality.rename_term_comp;exact q.
   + pose proof(ml _ paid)as q;cbn [rename_formula]in q;unfold Converted.height,Insertion.ceiling in q;
     cbn [rename_term]in q;unfold act in q;cbv beta in q;rewrite !ArithmeticEquality.rename_term_comp in q;unfold act,j;cbv beta;rewrite ?ArithmeticEquality.rename_term_comp;exact q.
   + pose proof(ml _ old)as q;rewrite TagPackets.formula_ren in q;unfold W in q;rewrite ArithmeticTermTowerBounds.iterate_rename in q.
     unfold act in q;cbv beta in q;rewrite !ArithmeticEquality.rename_term_comp in q.
     unfold act,b;rewrite !ArithmeticEquality.rename_term_comp;exact q.
   + pose proof(saved_after _ _ _ _ _ _ _ _ _ _ stored)as q.
     rewrite label_ren in q;unfold Insertion.label,act in q;cbv beta in q;rewrite !ArithmeticEquality.rename_term_comp in q;unfold act,j;cbv beta;rewrite ?ArithmeticEquality.rename_term_comp;exact q.
   + unfold Insertion.ceiling,act in hfit;cbn [rename_term]in hfit;cbv beta in hfit;rewrite !ArithmeticEquality.rename_term_comp in hfit;exact hfit.
   + change(derives N(TagPackets.ready_formula(rn l(Public.Q(rn k(rn g(rn f B)))(rn k(rn g(rn f ca)))))(rn l(act k(act g s)4))p raised marks))in after.
     rewrite Public.q_ren in after;unfold act in after;cbv beta in after;rewrite !ArithmeticEquality.rename_term_comp in after;unfold act,j;cbv beta;rewrite ?ArithmeticEquality.rename_term_comp;exact after.
   + pose proof(raised_after _ _ _ _ _ _ _ _ _ edge)as q;unfold act in q;cbv beta in q;
     rewrite !ArithmeticEquality.rename_term_comp in q.
     change(derives N(ArithmeticOffsetShiftProgram.fact(rn l(rn k(rn g(s 5))))
       (Succ(Space.width(W(rn j B))(Public.Q(rn j B)(rn j ca))))(Succ Zero)(Succ Zero)(rn l(rn k full))raised)).
     rewrite !ArithmeticEquality.rename_term_comp;exact q.
Qed.
Print Assumptions from_inputs.
